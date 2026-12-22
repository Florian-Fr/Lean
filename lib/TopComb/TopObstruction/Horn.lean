module

public import TopComb.TopObstruction.Rim
public import TauCeti.Topology.Homotopy.Extension.NDRPair
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Extending maps on the boundary of a simplex

For the obstruction argument in Theorem 6.3 of arXiv:1502.02975, a map of the boundary may be
changed by a homotopy so that it agrees with a given map on the horn opposite the first facet.
We use a single neighbourhood deformation for any nonempty family of facets, including the whole
boundary. Subtract the same small amount from the coordinates indexed by the family until one
vanishes, and normalize. The deformation preserves all the faces of the simplex.
-/

noncomputable section

open Convexity TauCeti unitInterval Finset

namespace TopComb.TopObstruction

namespace Facets

variable {k : ℕ}

private def point (w : Fin k → ℝ) (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ObSimplex k where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := hn i
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; exact ht

private theorem continuous_point {T : Type*} [TopologicalSpace T] (w : T → Fin k → ℝ)
    {hn : ∀ x i, 0 ≤ w x i} {ht : ∀ x, ∑ i, w x i = 1}
    (h : ∀ i, Continuous fun x => w x i) :
    Continuous fun x => point (w x) (hn x) (ht x) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous_iff]
  exact continuous_pi h

variable {s : Finset (Fin k)} (hs : s.Nonempty)

private def low (p : ObSimplex k) : ℝ := s.inf' hs p.weights

private theorem low_nn (p : ObSimplex k) : 0 ≤ low hs p :=
  le_inf' _ _ fun i _ => p.nonneg i

private theorem low_zero (p : ObSimplex k) :
    low hs p = 0 ↔ ∃ i ∈ s, p.weights i = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi, hm⟩ := exists_mem_eq_inf' hs p.weights
    exact ⟨i, hi, hm.symm.trans h⟩
  · rintro ⟨i, hi, hi0⟩
    exact le_antisymm ((inf'_le p.weights hi).trans hi0.le) (low_nn hs p)

private theorem continuous_low : Continuous (low hs) :=
  Continuous.finset_inf'_apply hs fun i _ => StdSimplex.continuous_weights_apply ℝ i

private def cut (z : I × ObSimplex k) : ℝ :=
  min (z.1.val / (2 * s.card)) (low hs z.2)

private theorem cut_nn (z : I × ObSimplex k) : 0 ≤ cut hs z :=
  le_min (div_nonneg z.1.2.1 (by positivity)) (low_nn hs z.2)

private theorem cut_lt (z : I × ObSimplex k) : 0 < 1 - s.card * cut hs z := by
  have h : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hu : cut hs z * (2 * s.card) ≤ z.1.val :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  linarith [z.1.2.2]

private theorem continuous_cut : Continuous (cut hs) :=
  (continuous_subtype_val.comp continuous_fst |>.div_const _).min
    ((continuous_low hs).comp continuous_snd)

private def wt (z : I × ObSimplex k) (i : Fin k) : ℝ :=
  (z.2.weights i - if i ∈ s then cut hs z else 0) / (1 - s.card * cut hs z)

private theorem wt_nn (z : I × ObSimplex k) (i : Fin k) : 0 ≤ wt hs z i := by
  refine div_nonneg (sub_nonneg.mpr ?_) (cut_lt hs z).le
  split
  · exact (min_le_right _ _).trans (inf'_le _ ‹i ∈ s›)
  · exact z.2.nonneg i

private theorem wt_sum (z : I × ObSimplex k) : ∑ i, wt hs z i = 1 := by
  unfold wt
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, sum_sub_distrib, StdSimplex.total_of_fintype,
    sum_ite_mem univ s (fun _ => cut hs z), univ_inter, sum_const, nsmul_eq_mul]
  exact div_self (cut_lt hs z).ne'

private def deform : C(I × ObSimplex k, ObSimplex k) where
  toFun z := point (wt hs z) (wt_nn hs z) (wt_sum hs z)
  continuous_toFun := by
    refine continuous_point _ fun i => ?_
    refine Continuous.div (Continuous.sub
      ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd) ?_)
      (continuous_const.sub (continuous_const.mul (continuous_cut hs))) (fun z => (cut_lt hs z).ne')
    by_cases hi : i ∈ s
    · simp only [hi, ite_true]
      exact continuous_cut hs
    · simp only [hi, ite_false]
      exact continuous_const

private theorem deform_of_cut_zero (z : I × ObSimplex k) (h : cut hs z = 0) :
    deform hs z = z.2 := by
  apply StdSimplex.ext
  ext i
  change wt hs z i = _
  simp [wt, h]

private def control : C(ObSimplex k, I) where
  toFun p := ⟨min 1 (2 * s.card * low hs p),
    le_min zero_le_one (mul_nonneg (by positivity) (low_nn hs p)), min_le_left _ _⟩
  continuous_toFun :=
    (continuous_const.min (continuous_const.mul (continuous_low hs))).subtype_mk _

/-- The union of the facets indexed by `s` is a neighbourhood deformation retract. -/
private def ndr : NDRPair {p : ObSimplex k | ∃ i ∈ s, p.weights i = 0} where
  control := control hs
  control_eq_zero_iff p := by
    change control hs p = 0 ↔ ∃ i ∈ s, p.weights i = 0
    rw [← low_zero hs, ← Subtype.coe_inj]
    change min 1 (2 * (s.card : ℝ) * low hs p) = 0 ↔ _
    have h : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    rcases le_total 1 (2 * (s.card : ℝ) * low hs p) with h₁ | h₁
    · rw [min_eq_left h₁]
      constructor
      · intro h'; norm_num at h'
      · intro h'; rw [h', mul_zero] at h₁; norm_num at h₁
    · rw [min_eq_right h₁, mul_eq_zero]
      simp [h.ne']
  deformation := deform hs
  deformation_zero x := by
    apply deform_of_cut_zero
    simp [cut, low_nn hs x]
  deformation_of_mem t x hx := by
    apply deform_of_cut_zero
    rw [cut, (low_zero hs x).mpr hx]
    exact min_eq_right (div_nonneg t.2.1 (by positivity))
  deformation_one_mem {x} hx := by
    have h : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    have hh : min 1 (2 * (s.card : ℝ) * low hs x) < 1 := hx
    have hu : cut hs (1, x) = low hs x := by
      refine min_eq_right ((le_div_iff₀ (by positivity)).mpr ?_)
      change low hs x * (2 * s.card) ≤ 1
      rw [mul_comm]
      exact ((min_lt_iff.mp hh).resolve_left (lt_irrefl _)).le
    obtain ⟨i, hi, hi0⟩ := exists_mem_eq_inf' hs x.weights
    refine ⟨i, hi, ?_⟩
    change wt hs (1, x) i = 0
    simp [wt, hi, hu, low, hi0]

private theorem support_subset (z : I × ObSimplex k) :
    ((ndr hs).deformation z).weights.support ⊆ z.2.weights.support := by
  intro i
  contrapose
  simp only [Finsupp.mem_support_iff, not_not]
  intro hi
  change wt hs z i = 0
  by_cases h : i ∈ s
  · have h0 : cut hs z = 0 :=
      le_antisymm ((min_le_right _ _).trans ((inf'_le z.2.weights h).trans hi.le)) (cut_nn hs z)
    simp [wt, hi, h0]
  · simp [wt, h, hi]

end Facets


theorem mem_rim_iff {k : ℕ} (p : ObSimplex (k + 1)) :
    p.weights.support.card ≤ k ↔ ∃ i, p.weights i = 0 := by
  constructor
  · intro h
    by_contra! hne
    have hu : p.weights.support = univ :=
      eq_univ_of_forall fun i => Finsupp.mem_support_iff.mpr (hne i)
    simp [hu] at h
  · rintro ⟨i, hi⟩
    have := card_lt_univ_of_notMem (s := p.weights.support) (x := i) (by simp [hi])
    simpa using this

private def rimNdr (k : ℕ) :
    NDRPair {p : ObSimplex (k + 1) | p.weights.support.card ≤ k} := by
  have h : {p : ObSimplex (k + 1) | p.weights.support.card ≤ k} =
      {p : ObSimplex (k + 1) | ∃ i ∈ univ, p.weights i = 0} := by
    ext p
    simp [mem_rim_iff]
  rw [h]
  exact Facets.ndr univ_nonempty

/-- **Extension over a simplex.** A nullhomotopic map on its boundary extends continuously to
the simplex. This is the extension criterion used in Theorem 6.3 of arXiv:1502.02975. -/
theorem extend_rim {Y : Type*} [TopologicalSpace Y] {n : ℕ} {f : C(Rim (n + 1), Y)}
    (h : f.Nullhomotopic) :
    ∃ F : C(ObSimplex (n + 2), Y), ∀ p : Rim (n + 1), F p.1 = f p := by
  obtain ⟨y, ⟨H⟩⟩ := h
  have N := rimNdr (n + 1)
  obtain ⟨F, G, hG⟩ := N.hasHomotopyExtensionProperty.exists_homotopy_of_restrict N.isClosed
    (ContinuousMap.const _ y) (g := f) H.symm
  refine ⟨F, fun p => ?_⟩
  exact (G.apply_one _).symm.trans ((hG 1 p).trans (H.symm.apply_one _))

private def horn (n : ℕ) : Set (Rim (n + 1)) :=
  {p | ∃ i : Fin (n + 2), i ≠ 0 ∧ p.1.weights i = 0}

private def hornNdr (n : ℕ) : NDRPair (horn n) := by
  let s : Finset (Fin (n + 2)) := univ.erase 0
  have hs : s.Nonempty := ⟨1, by simp [s]⟩
  have h : horn n = (Subtype.val ⁻¹' {p : ObSimplex (n + 2) | ∃ i ∈ s, p.weights i = 0}
      : Set (Rim (n + 1))) := by
    ext p
    simp [horn, s]
  rw [h]
  exact (Facets.ndr hs).restrict (Y := {p | p.weights.support.card ≤ n + 1}) (fun t p hp =>
    (card_le_card (Facets.support_subset hs (t, p))).trans hp)

private theorem horn_null (n : ℕ) : (ContinuousMap.subtypeVal (horn n)).Nullhomotopic := by
  let e : ObSimplex (n + 2) := StdSimplex.single 0
  have he : e.weights.support.card ≤ n + 1 :=
    (mem_rim_iff e).mpr ⟨1, by simp [e]⟩
  let w : I × horn n → Fin (n + 2) → ℝ := fun z i =>
    (1 - z.1.val) * z.2.1.1.weights i + z.1.val * e.weights i
  have hn : ∀ z i, 0 ≤ w z i := fun z i =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.2.2) (z.2.1.1.nonneg i))
      (mul_nonneg z.1.2.1 (e.nonneg i))
  have ht : ∀ z, ∑ i, w z i = 1 := fun z => by
    simp [w, sum_add_distrib, ← mul_sum]
  let u (z : I × horn n) := Facets.point (w z) (hn z) (ht z)
  have hu : Continuous u := by
    refine Facets.continuous_point _ fun i => ?_
    unfold w
    fun_prop
  have hb : ∀ z, (u z).weights.support.card ≤ n + 1 := by
    intro z
    obtain ⟨i, hi, hi0⟩ := z.2.2
    refine (mem_rim_iff _).mpr ⟨i, ?_⟩
    change w z i = 0
    simp [w, hi0, e, Ne.symm hi]
  refine ⟨⟨e, he⟩, ⟨⟨⟨fun z => ⟨u z, hb z⟩, hu.subtype_mk _⟩, ?_, ?_⟩⟩⟩
  · intro p
    apply Subtype.ext
    apply StdSimplex.ext
    ext i
    change w (0, p) i = p.1.1.weights i
    simp [w]
  · intro p
    apply Subtype.ext
    apply StdSimplex.ext
    ext i
    change w (1, p) i = e.weights i
    simp [w]

/-- **Prescribing the map on a horn.** For a path-connected target one may choose any
representative on the horn, up to homotopy on the whole boundary. This is the modification of a
single face used in Theorem 6.3 of arXiv:1502.02975. -/
theorem homotopic_agree_horn {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (n : ℕ) (f g : C(Rim (n + 1), Y)) :
    ∃ f' : C(Rim (n + 1), Y), f'.Homotopic f ∧
      ∀ p : Rim (n + 1), (∃ i : Fin (n + 2), i ≠ 0 ∧ p.1.weights i = 0) → f' p = g p := by
  obtain ⟨e, h⟩ := horn_null n
  obtain ⟨γ⟩ := PathConnectedSpace.joined (f e) (g e)
  have hh : (f.restrict (horn n)).Homotopic (g.restrict (horn n)) :=
    ((ContinuousMap.Homotopic.refl f).comp h).trans
      ((show (ContinuousMap.const (horn n) (f e)).Homotopic
        (ContinuousMap.const (horn n) (g e)) from ⟨γ.toHomotopyConst⟩).trans
          ((ContinuousMap.Homotopic.refl g).comp h).symm)
  obtain ⟨H⟩ := hh
  have N := hornNdr n
  obtain ⟨f', G, hG⟩ :=
    N.hasHomotopyExtensionProperty.exists_homotopy_of_restrict N.isClosed f H
  refine ⟨f', ⟨G.symm⟩, fun p hp => ?_⟩
  exact (G.apply_one _).symm.trans ((hG 1 ⟨p, hp⟩).trans (H.apply_one _))

end TopComb.TopObstruction
