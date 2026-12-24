module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TopComb.Arrangement.TripleFiveLemma

/-!
# The open cone over an order complex

Let `P` be a finite partially ordered set. The functions `s ≥ 0` on `P` whose support is a chain
form a closed cone (`TopComb.chainCone`) in the space of all functions. It is the open cone over the
geometric realization of the order complex `Δ(P)`. The functions of sum at most `1` form a compact
contractible subspace (`TopComb.coneBall`), and the functions of sum `1` are the points of `Δ(P)` in
barycentric coordinates (`TopComb.realizationHomeomorphConeLink`). The open cone is homeomorphic to
the complement of the functions of sum `1` in the compact cone; hence its cohomology with compact
supports is the cohomology of the pair (`TopComb.chainConeEquiv`).
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped OnePoint

namespace TopComb

variable (P : Type) [PartialOrder P]

/-- The functions `s ≥ 0` on a partially ordered set whose support is a chain. -/
def chainCone : Set (P → ℝ) :=
  {s | (∀ a, 0 ≤ s a) ∧ ∀ a b, s a ≠ 0 → s b ≠ 0 → a ≤ b ∨ b ≤ a}

variable {P}

/-- Nonnegative multiples of the elements of the chain cone belong to the chain cone. -/
theorem smul_mem_chainCone {s : P → ℝ} (hs : s ∈ chainCone P) {c : ℝ} (hc : 0 ≤ c) :
    c • s ∈ chainCone P :=
  ⟨fun a => mul_nonneg hc (hs.1 a), fun a b ha hb => hs.2 a b
    (fun h => ha (by rw [Pi.smul_apply, h, smul_zero]))
    fun h => hb (by rw [Pi.smul_apply, h, smul_zero])⟩

/-- The function `0` belongs to the chain cone. -/
theorem zero_mem_chainCone : (0 : P → ℝ) ∈ chainCone P :=
  ⟨fun _ => le_rfl, fun _ _ h => absurd rfl h⟩

/-- The chain cone of a finite partially ordered set is closed. -/
theorem isClosed_chainCone : IsClosed (chainCone P) := by
  have h : chainCone P = {s | ∀ a, 0 ≤ s a} ∩ {s | ∀ a b, (s a = 0 ∨ s b = 0) ∨ a ≤ b ∨ b ≤ a} := by
    ext s
    refine and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun b => ?_)
    tauto
  rw [h]
  refine IsClosed.inter ?_ ?_
  · rw [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      ((isClosed_eq (continuous_apply a) continuous_const).union
        (isClosed_eq (continuous_apply b) continuous_const)).union isClosed_const

variable (P) in
/-- The open cones over the order complexes of a partially ordered set and of its dual agree. -/
def chainConeDualHomeomorph : chainCone P ≃ₜ chainCone Pᵒᵈ where
  toFun s := ⟨s.1, s.2.1, fun a b ha hb => (s.2.2 a b ha hb).symm⟩
  invFun s := ⟨s.1, s.2.1, fun a b ha hb => (s.2.2 a b ha hb).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable [Fintype P]

variable (P) in
/-- The functions `s ≥ 0` of sum at most `1` whose support is a chain: the compact cone over the
order complex. -/
def coneBall : Set (P → ℝ) := {s | s ∈ chainCone P ∧ ∑ a, s a ≤ 1}

variable (P) in
/-- The functions of sum `1` in the compact cone. -/
def coneLink : Set (coneBall P) := {z | ∑ a, z.1 a = 1}

/-- The part of the chain cone with the sum of the coordinates at most `1` is closed. -/
theorem isClosed_coneBall : IsClosed (coneBall P) :=
  isClosed_chainCone.inter
    (isClosed_le (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)

/-- The part of the ball with the sum of the coordinates equal to `1` is closed. -/
theorem isClosed_coneLink : IsClosed (coneLink P) :=
  isClosed_eq ((continuous_finsetSum _ fun a _ => continuous_apply a).comp continuous_subtype_val)
    continuous_const

/-- The ball of the chain cone is compact. -/
instance compactSpace_coneBall : CompactSpace (coneBall P) := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : P → ℝ) 1) isClosed_coneBall fun s hs => ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [Real.norm_of_nonneg (hs.1.1 a)]
  exact (Finset.single_le_sum (fun a _ => hs.1.1 a) (Finset.mem_univ a)).trans hs.2

/-- The ball of the chain cone is contractible, since it is star-shaped with respect to `0`. -/
instance contractibleSpace_coneBall : ContractibleSpace (coneBall P) := by
  have h₀ : (0 : P → ℝ) ∈ coneBall P := ⟨zero_mem_chainCone, by simp⟩
  have h : StarConvex ℝ 0 (coneBall P) := by
    rw [starConvex_zero_iff]
    intro s hs c hc hc'
    refine ⟨smul_mem_chainCone hs.1 hc, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun a _ => hs.1.1 a) hc').trans hs.2
  exact h.contractibleSpace ⟨0, h₀⟩

/-! ### The open cone in the compact cone -/

/-- The sum of the coordinates of an element of the chain cone is nonnegative. -/
theorem sum_nonneg_of_mem_chainCone {s : P → ℝ} (hs : s ∈ chainCone P) : 0 ≤ ∑ a, s a :=
  Finset.sum_nonneg fun a _ => hs.1 a

omit [PartialOrder P] in
/-- The sum of the coordinates is homogeneous. -/
theorem sum_smul_apply (c : ℝ) (s : P → ℝ) : ∑ a, (c • s) a = c * ∑ a, s a := by
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

variable (P) in
/-- The open cone is homeomorphic to the set of the functions of sum less than `1` in the compact
cone, by `s ↦ s / (1 + ∑ s a)`. -/
def chainConeHomeomorph : chainCone P ≃ₜ ↥(coneLink P)ᶜ where
  toFun s := ⟨⟨(1 + ∑ a, s.1 a)⁻¹ • s.1, smul_mem_chainCone s.2
      (inv_nonneg.2 (add_nonneg zero_le_one (sum_nonneg_of_mem_chainCone s.2))), by
        have := sum_nonneg_of_mem_chainCone s.2
        rw [sum_smul_apply, inv_mul_le_iff₀ (by linarith)]
        linarith⟩, fun h => by
        have := sum_nonneg_of_mem_chainCone s.2
        have h' : ∑ a, ((1 + ∑ a, s.1 a)⁻¹ • s.1) a = 1 := h
        rw [sum_smul_apply, inv_mul_eq_iff_eq_mul₀ (by linarith)] at h'
        linarith⟩
  invFun z := ⟨(1 - ∑ a, z.1.1 a)⁻¹ • z.1.1, smul_mem_chainCone z.1.2.1
    (inv_nonneg.2 (sub_nonneg.2 z.1.2.2))⟩
  left_inv s := by
    have := sum_nonneg_of_mem_chainCone s.2
    refine Subtype.ext ?_
    change (1 - ∑ a, ((1 + ∑ a, s.1 a)⁻¹ • s.1) a)⁻¹ • (1 + ∑ a, s.1 a)⁻¹ • s.1 = s.1
    rw [sum_smul_apply, smul_smul]
    have h : (1 : ℝ) + ∑ a, s.1 a ≠ 0 := by linarith
    convert one_smul ℝ s.1 using 2
    field_simp
    ring
  right_inv z := by
    have h : (1 : ℝ) - ∑ a, z.1.1 a ≠ 0 := sub_ne_zero.2 (Ne.symm z.2)
    refine Subtype.ext (Subtype.ext ?_)
    change (1 + ∑ a, ((1 - ∑ a, z.1.1 a)⁻¹ • z.1.1) a)⁻¹ • (1 - ∑ a, z.1.1 a)⁻¹ • z.1.1 = z.1.1
    rw [sum_smul_apply, smul_smul]
    convert one_smul ℝ z.1.1 using 2
    field_simp
    ring
  continuous_toFun := by
    have h : Continuous fun s : chainCone P => (1 + ∑ a, s.1 a)⁻¹ • s.1 := by
      have h₁ : Continuous fun s : chainCone P => 1 + ∑ a, s.1 a := by fun_prop
      refine (h₁.inv₀ fun s => ?_).smul continuous_subtype_val
      have := sum_nonneg_of_mem_chainCone s.2
      linarith
    exact (h.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun z : ↥(coneLink P)ᶜ => (1 - ∑ a, z.1.1 a)⁻¹ • z.1.1 := by
      have h₁ : Continuous fun z : ↥(coneLink P)ᶜ => 1 - ∑ a, z.1.1 a := by fun_prop
      exact (h₁.inv₀ fun z => sub_ne_zero.2 (Ne.symm z.2)).smul
        (continuous_subtype_val.comp continuous_subtype_val)
    exact h.subtype_mk _

/-- The chain cone is an open subset of its ball, by `TopComb.chainConeHomeomorph`. -/
theorem isOpenEmbedding_chainConeHomeomorph :
    IsOpenEmbedding fun s => (chainConeHomeomorph P s : coneBall P) :=
  (isClosed_coneLink.isOpen_compl.isOpenEmbedding_subtypeVal).comp
    (chainConeHomeomorph P).isOpenEmbedding

/-- The complement of the image of the chain cone in the ball is the link. -/
theorem compl_range_chainConeHomeomorph :
    (range fun s => (chainConeHomeomorph P s : coneBall P))ᶜ = coneLink P := by
  have h : (range fun s => (chainConeHomeomorph P s : coneBall P)) = (coneLink P)ᶜ := by
    rw [show (fun s => (chainConeHomeomorph P s : coneBall P)) =
      Subtype.val ∘ chainConeHomeomorph P from rfl, range_comp,
      (chainConeHomeomorph P).surjective.range_eq, image_univ, Subtype.range_coe]
  rw [h, compl_compl]

/-- **The cohomology with compact supports of the open cone** over the order complex is the
cohomology of the compact cone relative to its boundary. -/
def chainConeEquiv {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) :
    Cech.cohomology PUnit.{1} (OnePoint (chainCone P)) {∞} M n ≃ₗ[R]
      Cech.cohomology PUnit.{1} (coneBall P) (coneLink P) M n :=
  Cech.openEmbeddingEquiv M n isOpenEmbedding_chainConeHomeomorph compl_range_chainConeHomeomorph

/-! ### The boundary of the compact cone -/

variable (P) in
/-- **The geometric realization of the order complex**, in barycentric coordinates, is the space of
the functions `s ≥ 0` of sum `1` whose support is a chain. -/
def realizationHomeomorphConeLink : (orderComplex P).Realization ≃ₜ ↥(coneLink P) := by
  classical
  have hfin : (orderComplex P).faces.Finite := Set.toFinite _
  have key : ∀ s : P → ℝ, s ∈ range (fun x : (orderComplex P).Realization => (x.1 : P → ℝ)) ↔
      s ∈ chainCone P ∧ ∑ a, s a = 1 := by
    intro s
    rw [mem_range_realization_coe_iff]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      refine ⟨⟨h₀, fun a b ha hb => ?_⟩, h₁⟩
      have hc := (mem_orderComplex_iff.1 h₂).2
      refine hc.total ?_ ?_ <;> simpa
    · rintro ⟨⟨h₀, hc⟩, h₁⟩
      refine ⟨h₀, h₁, mem_orderComplex_iff.2 ⟨?_, fun a ha b hb _ => ?_⟩⟩
      · rw [Finset.nonempty_iff_ne_empty]
        intro h
        have hs : s = 0 := by
          have := Finsupp.support_eq_empty.1 h
          exact funext fun a => DFunLike.congr_fun this a
        simp [hs] at h₁
      · simp only [Finset.mem_coe, Finsupp.mem_support_iff] at ha hb
        exact hc a b (by simpa using ha) (by simpa using hb)
  exact (realizationHomeomorphRange _ hfin).trans
    { toFun := fun s => ⟨⟨s.1, ((key s.1).1 s.2).1, ((key s.1).1 s.2).2.le⟩, ((key s.1).1 s.2).2⟩
      invFun := fun z => ⟨z.1.1, (key z.1.1).2 ⟨z.1.2.1, z.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

end TopComb
