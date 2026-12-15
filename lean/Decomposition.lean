import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith

/-!
Continuous versions of conditional expectations, optimal Lipschitz approximation,
and simultaneous testing of closed constraints by one weighted sum.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal
noncomputable section
namespace Decomposition

variable {X : Type*} [MetricSpace X]

/-- The relation is single-valued over its projection. -/
def Single (S : Set (X × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2

/-- The graph of a compact single-valued relation admits a continuous extension. -/
theorem compact_selection {S : Set (X × ℝ)} (hS : IsCompact S) :
    Single S ↔ ∃ u : C(X, ℝ), ∀ p ∈ S, u p.1 = p.2 := by
  constructor
  · intro hs
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let e : S → X := fun p => p.val.1
    have he : Continuous e := continuous_fst.comp continuous_subtype_val
    have hi : Function.Injective e := by
      intro p q hpq
      exact Subtype.ext (Prod.ext hpq (hs p p.property q q.property hpq))
    let b : C(S, ℝ) := ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩
    obtain ⟨u, hu⟩ := ContinuousMap.exists_extension' (he.isClosedEmbedding hi) b
    exact ⟨u, fun p hp => congrFun hu ⟨p, hp⟩⟩
  · rintro ⟨u, hu⟩ p hp q hq he
    rw [← hu p hp, ← hu q hq, he]

/-- One-sided constraints suffice since both orders are tested. -/
def Compatible (S : Set (X × ℝ)) (L r : ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.2 - q.2 ≤ L * dist p.1 q.1 + 2 * r

def Slope (u : X → ℝ) (L : ℝ) : Prop :=
  ∀ x y, u x - u y ≤ L * dist x y

lemma slope_continuous {u : X → ℝ} {L : ℝ} (hL : 0 ≤ L) (hu : Slope u L) :
    Continuous u := by
  have hlip : LipschitzWith ⟨L, hL⟩ u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    change |u x - u y| ≤ L * dist x y
    refine abs_le.mpr ⟨?_, hu x y⟩
    have h := hu y x
    rw [dist_comm y x] at h
    linarith
  exact hlip.continuous

/-- Sharp feasibility, including a zero slope and the empty relation.
The upper envelope is an infimum of cones. -/
theorem envelope_iff (S : Set (X × ℝ)) {L r : ℝ} (hL : 0 ≤ L) :
    (∃ u : X → ℝ, Slope u L ∧ ∀ p ∈ S, |u p.1 - p.2| ≤ r) ↔ Compatible S L r := by
  constructor
  · rintro ⟨u, hu, hfit⟩ p hp q hq
    linarith [(abs_le.mp (hfit p hp)).1, (abs_le.mp (hfit q hq)).2, hu p.1 q.1]
  intro h
  rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
  · subst S
    refine ⟨fun _ => 0, ?_, by simp⟩
    intro x y
    exact (sub_self (0 : ℝ)).le.trans (mul_nonneg hL dist_nonneg)
  let cone (x : X) (p : X × ℝ) := p.2 + r + L * dist x p.1
  let u (x : X) := sInf (cone x '' S)
  have below (x : X) (p : X × ℝ) (hp : p ∈ S) :
      p.2 - r - L * dist p.1 x ≤ u x := by
    refine le_csInf (Set.Nonempty.image _ ⟨a, ha⟩) ?_
    rintro t ⟨q, hq, rfl⟩
    dsimp [cone]
    linarith [h p hp q hq, mul_le_mul_of_nonneg_left (dist_triangle p.1 x q.1) hL]
  have hb (x : X) : BddBelow (cone x '' S) := by
    refine ⟨a.2 - r - L * dist a.1 x, ?_⟩
    rintro t ⟨q, hq, rfl⟩
    dsimp [cone]
    linarith [h a ha q hq, mul_le_mul_of_nonneg_left (dist_triangle a.1 x q.1) hL]
  have above (x : X) (p : X × ℝ) (hp : p ∈ S) : u x ≤ cone x p :=
    csInf_le (hb x) (mem_image_of_mem _ hp)
  refine ⟨u, ?_, ?_⟩
  · intro x y
    apply sub_le_comm.mp
    refine le_csInf (Set.Nonempty.image _ ⟨a, ha⟩) ?_
    rintro t ⟨q, hq, rfl⟩
    have hq' := above x q hq
    dsimp [cone] at hq' ⊢
    linarith [mul_le_mul_of_nonneg_left (dist_triangle x y q.1) hL]
  · intro p hp
    have hl := below p.1 p hp
    have hr := above p.1 p hp
    simp only [cone, dist_self, mul_zero, sub_zero, add_zero] at hl hr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

section Graph

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {h : X → ℝ}

/-- Support of the joint law of a point and a scalar observable. -/
def joint (μ : Measure X) (h : X → ℝ) : Set (X × ℝ) :=
  (μ.map fun x => (x, h x)).support

theorem closed_test (hh : Measurable h) {D : Set (X × ℝ)} (hD : IsClosed D) :
    joint μ h ⊆ D ↔ ∀ᵐ x ∂μ, (x, h x) ∈ D := by
  let F : X → X × ℝ := fun x => (x, h x)
  have hF : Measurable F := measurable_id.prodMk hh
  constructor
  · intro hs
    have ha : ∀ᵐ p ∂μ.map F, p ∈ (μ.map F).support := Measure.support_mem_ae
    exact (ae_of_ae_map hF.aemeasurable ha).mono fun _ hx => hs hx
  · intro ha
    apply Measure.support_subset_of_isClosed hD
    exact (ae_map_iff hF.aemeasurable (p := fun p => p ∈ D) hD.measurableSet).mpr ha

/-- All errors are essential sup errors. -/
theorem sharp_error (μ : Measure X) (hh : Measurable h) {L r : ℝ} (hL : 0 ≤ L) :
    (∃ u : X → ℝ, Slope u L ∧ ∀ᵐ x ∂μ, |u x - h x| ≤ r) ↔
    Compatible (joint μ h) L r := by
  rw [← envelope_iff _ hL]
  apply exists_congr
  intro u
  refine and_congr_right fun hu => ?_
  have hc : IsClosed {p : X × ℝ | |u p.1 - p.2| ≤ r} :=
    isClosed_le (((slope_continuous hL hu).comp continuous_fst).sub continuous_snd).abs
      continuous_const
  exact (closed_test (μ := μ) hh hc).symm

/-- For a bounded observable on a compact space, joint support detects continuous versions. -/
theorem version_iff [CompactSpace X] (hh : Measurable h) {a b : ℝ}
    (hb : ∀ᵐ x ∂μ, h x ∈ Icc a b) :
    (∃ u : C(X, ℝ), ∀ᵐ x ∂μ, u x = h x) ↔ Single (joint μ h) := by
  have hbox : joint μ h ⊆ (univ : Set X) ×ˢ Icc a b :=
    (closed_test hh (isClosed_univ.prod isClosed_Icc)).mpr
      (hb.mono fun _ hx => ⟨mem_univ _, hx⟩)
  have hc : IsCompact (joint μ h) :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset Measure.isClosed_support hbox
  rw [compact_selection hc]
  apply exists_congr
  intro u
  have hu : IsClosed {p : X × ℝ | u p.1 = p.2} :=
    isClosed_eq (u.continuous.comp continuous_fst) continuous_snd
  exact (closed_test (μ := μ) hh hu).symm

/-- Real conditional-expectation formulation of KMRR Lemma 6.2. -/
def RegularProjection (μ : Measure X) (T : X → X) : Prop :=
  ∀ f : C(X, ℝ), ∃ u : C(X, ℝ), ∀ᵐ x ∂μ, u x = (μ[⇑f | MeasurableSpace.invariants T]) x

theorem projection_iff [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) :
    RegularProjection μ T ↔
    ∀ f : C(X, ℝ), Single (joint μ (μ[⇑f | MeasurableSpace.invariants T])) := by
  have hm := MeasurableSpace.invariants_le T
  unfold RegularProjection
  apply forall_congr'
  intro f
  have hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hmeas : Measurable (μ[⇑f | MeasurableSpace.invariants T]) :=
    ((stronglyMeasurable_condExp (μ := μ) (m := MeasurableSpace.invariants T)
      (f := ⇑f)).mono hm).measurable
  have hcomp := isCompact_range f.continuous
  obtain ⟨a, ha⟩ := hcomp.bddBelow
  obtain ⟨b, hb⟩ := hcomp.bddAbove
  have hlo := condExp_mono (m := MeasurableSpace.invariants T) (integrable_const a) hf
    (Eventually.of_forall fun x => ha (mem_range_self x))
  have hhi := condExp_mono (m := MeasurableSpace.invariants T) hf (integrable_const b)
    (Eventually.of_forall fun x => hb (mem_range_self x))
  rw [condExp_const hm] at hlo hhi
  apply version_iff hmeas (a := a) (b := b)
  filter_upwards [hlo, hhi] with x hx hy using ⟨hx, hy⟩


omit [SecondCountableTopology X] [BorelSpace X] in
/-- Distinct component values at an intersecting support forbid continuity.
The two component measures only have to be absolutely continuous with respect
to the ambient one. -/
theorem collision {ν η : Measure X} (hν : ν ≪ μ) (hη : η ≪ μ)
    {x : X} (hx : x ∈ ν.support) (hy : x ∈ η.support)
    {a b : ℝ} (ha : ∀ᵐ z ∂ν, h z = a) (hb : ∀ᵐ z ∂η, h z = b)
    (hne : a ≠ b) : ¬ ∃ u : C(X, ℝ), ∀ᵐ z ∂μ, u z = h z := by
  rintro ⟨u, hu⟩
  have force (ρ : Measure X) (hρ : ρ ≪ μ) (hs : x ∈ ρ.support) (t : ℝ)
      (ht : ∀ᵐ z ∂ρ, h z = t) : u x = t := by
    have ht' : ∀ᵐ z ∂ρ, u z = h z := hρ.ae_le hu
    have he : ∀ᵐ z ∂ρ, u z = t := by
      filter_upwards [ht', ht] with z hz he using hz.trans he
    have hc : IsClosed {z | u z = t} := isClosed_eq u.continuous continuous_const
    exact Measure.support_subset_of_isClosed hc he hs
  exact hne ((force ν hν hx a ha).symm.trans (force η hη hy b hb))

end Graph

section Universal

variable [SecondCountableTopology X] [MeasurableSpace X]
variable {I Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]

/-- The index set can be uncountable. Each index carries a label and a measure. -/
def incidence (ν : I → Measure X) (label : I → Y) : Set (X × Y) :=
  {p | ∃ i, p.1 ∈ (ν i).support ∧ p.2 = label i}

/-- A countable selection of components tests every closed constraint at once. -/
theorem select_indices (ν : I → Measure X) (label : I → Y)
    (hne : (incidence ν label).Nonempty) :
    ∃ j : ℕ → I, ∀ D : Set (X × Y), IsClosed D →
      ((∀ n, ∀ᵐ x ∂ν (j n), (x, label (j n)) ∈ D) ↔ incidence ν label ⊆ D) := by
  let S := incidence ν label
  have _ : Nonempty S := hne.to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
  have hh (n : ℕ) : ∃ i, (d n).val.1 ∈ (ν i).support ∧ (d n).val.2 = label i :=
    (d n).property
  choose j hj he using hh
  refine ⟨j, fun D hD => ⟨?_, ?_⟩⟩
  · intro hall p hp
    have hcl : IsClosed {q : S | q.val ∈ D} := hD.preimage continuous_subtype_val
    have hsub : Set.range d ⊆ {q : S | q.val ∈ D} := by
      rintro _ ⟨n, rfl⟩
      have hs : IsClosed {x : X | (x, label (j n)) ∈ D} :=
        hD.preimage (continuous_id.prodMk continuous_const)
      have hmem : ((d n).val.1, label (j n)) ∈ D :=
        Measure.support_subset_of_isClosed hs (hall n) (hj n)
      rw [← he n] at hmem
      exact hmem
    exact closure_minimal hsub hcl (hd ⟨p, hp⟩)
  · intro hs n
    have ha : ∀ᵐ x ∂ν (j n), x ∈ (ν (j n)).support := Measure.support_mem_ae
    exact ha.mono fun x hx => hs ⟨j n, hx, rfl⟩

/-- The countable mixture works for all closed tests and all assignments agreeing
almost surely on the chosen components. The weights only need to be positive. -/
theorem universal_mixture (ν : I → Measure X) (label : I → Y)
    (hne : (incidence ν label).Nonempty) :
    ∃ j : ℕ → I, ∀ w : ℕ → ℝ≥0∞, (∀ n, w n ≠ 0) →
      ∀ k : X → Y, (∀ n, ∀ᵐ x ∂ν (j n), k x = label (j n)) →
      ∀ D : Set (X × Y), IsClosed D →
      ((∀ᵐ x ∂Measure.sum (fun n => w n • ν (j n)), (x, k x) ∈ D) ↔
        incidence ν label ⊆ D) := by
  obtain ⟨j, hj⟩ := select_indices ν label hne
  refine ⟨j, fun w hw k hk D hD => ?_⟩
  rw [Measure.ae_sum_iff, ← hj D hD]
  apply forall_congr'
  intro n
  rw [Measure.ae_ennreal_smul_measure_iff (hw n)]
  constructor
  · intro hh
    filter_upwards [hh, hk n] with x hx he using he ▸ hx
  · intro hh
    filter_upwards [hh, hk n] with x hx he
    rwa [he]


/-- A single sequence also tests the joint law of each continuous real
observable on the label space. Only the almost-sure component identities
on the selected summands are needed. -/
theorem scalar_mixture (ν : I → Measure X) (label : I → Y)
    (hne : (incidence ν label).Nonempty) :
    ∃ j : ℕ → I, ∀ w : ℕ → ℝ≥0∞, (∀ n, w n ≠ 0) →
      ∀ F : C(Y, ℝ), ∀ h : X → ℝ, (∀ n, ∀ᵐ x ∂ν (j n), h x = F (label (j n))) →
      ∀ u : C(X, ℝ), ∀ r : ℝ,
      ((∀ᵐ x ∂Measure.sum (fun n => w n • ν (j n)), |u x - h x| ≤ r) ↔
        ∀ i, ∀ x ∈ (ν i).support, |u x - F (label i)| ≤ r) := by
  obtain ⟨j, hj⟩ := select_indices ν label hne
  refine ⟨j, fun w hw F h hh u r => ?_⟩
  let D := {p : X × Y | |u p.1 - F p.2| ≤ r}
  have hD : IsClosed D :=
    isClosed_le ((u.continuous.comp continuous_fst).sub
      (F.continuous.comp continuous_snd)).abs continuous_const
  have hsub : incidence ν label ⊆ D ↔
      ∀ i, ∀ x ∈ (ν i).support, |u x - F (label i)| ≤ r := by
    constructor
    · intro hs i x hx
      exact hs (show (x, label i) ∈ incidence ν label from ⟨i, hx, rfl⟩)
    · rintro hs ⟨x,y⟩ ⟨i, hx, he⟩
      change y = label i at he
      subst y
      exact hs i x hx
  rw [Measure.ae_sum_iff, ← hsub, ← hj D hD]
  apply forall_congr'
  intro n
  rw [Measure.ae_ennreal_smul_measure_iff (hw n)]
  change (∀ᵐ x ∂ν (j n), |u x - h x| ≤ r) ↔
    ∀ᵐ x ∂ν (j n), |u x - F (label (j n))| ≤ r
  constructor
  · intro ha
    filter_upwards [ha, hh n] with x hx he
    rwa [← he]
  · intro ha
    filter_upwards [ha, hh n] with x hx he
    rwa [he]

end Universal

end Decomposition

#print axioms Decomposition.compact_selection
#print axioms Decomposition.slope_continuous
#print axioms Decomposition.envelope_iff
#print axioms Decomposition.closed_test
#print axioms Decomposition.sharp_error
#print axioms Decomposition.version_iff
#print axioms Decomposition.projection_iff
#print axioms Decomposition.select_indices
#print axioms Decomposition.universal_mixture
#print axioms Decomposition.collision
#print axioms Decomposition.scalar_mixture
