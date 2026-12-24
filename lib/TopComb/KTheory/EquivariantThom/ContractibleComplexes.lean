module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TopComb.KTheory.EquivariantPairs.InvariantBundles

/-!
# Alternating sums of contractible complexes and the exterior powers

Let `B₀ → B₁ → ⋯ → B_N` be a complex with a contraction in an additive category with split
idempotents. Then the alternating sum of the classes `[Bᵢ]` in the split Grothendieck group is zero
(`TopComb.sum_of_contraction`).

For a vector `v` and a linear form `d` on a vector space `V` the multiplication with `v` and the
contraction with `d` are linear maps `v ∧ · : Λⁱ V → Λⁱ⁺¹ V` and `d ⌋ · : Λⁱ⁺¹ V → Λⁱ V`
(`TopComb.ExteriorKoszul.wedge`, `TopComb.ExteriorKoszul.contract`) with
`d ⌋ (v ∧ x) + v ∧ (d ⌋ x) = d(v) x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb

/-! ### Alternating sums -/

section Telescope

universe w v u

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C] [Preadditive C]
  [HasBinaryBiproducts C] [IsIdempotentComplete C]

open SplitK0 (idemImage of_idemImage)

/-- The classes of the images of `a b` and of `b a` agree. -/
theorem of_idemImage_comm {A B : C} (a : A ⟶ B) (b : B ⟶ A) (h : (a ≫ b) ≫ a ≫ b = a ≫ b)
    (h' : (b ≫ a) ≫ b ≫ a = b ≫ a) : (SplitK0.of (idemImage (a ≫ b) h) : SplitK0.{w} C) =
      SplitK0.of (idemImage (b ≫ a) h') := by
  obtain ⟨F, ι, π, h1, h2⟩ := IsIdempotentComplete.idempotents_split A (a ≫ b) h
  obtain ⟨F', ι', π', h1', h2'⟩ := IsIdempotentComplete.idempotents_split B (b ≫ a) h'
  rw [of_idemImage h h1 h2, of_idemImage h' h1' h2']
  have e1 : ι ≫ a ≫ b = ι := by rw [← h2, ← Category.assoc, h1, Category.id_comp]
  have e2 : ι' ≫ b ≫ a = ι' := by rw [← h2', ← Category.assoc, h1', Category.id_comp]
  refine SplitK0.of_congr ⟨ι ≫ a ≫ π', ι' ≫ b ≫ π, ?_, ?_⟩
  · calc _ = ι ≫ a ≫ (π' ≫ ι') ≫ b ≫ π := by simp only [Category.assoc]
      _ = (ι ≫ a ≫ b) ≫ (a ≫ b) ≫ π := by rw [h2']; simp only [Category.assoc]
      _ = (ι ≫ a ≫ b) ≫ π := by rw [e1, ← Category.assoc, e1]
      _ = _ := by rw [e1, h1]
  · calc _ = ι' ≫ b ≫ (π ≫ ι) ≫ a ≫ π' := by simp only [Category.assoc]
      _ = (ι' ≫ b ≫ a) ≫ (b ≫ a) ≫ π' := by rw [h2]; simp only [Category.assoc]
      _ = (ι' ≫ b ≫ a) ≫ π' := by rw [e2, ← Category.assoc, e2]
      _ = _ := by rw [e2, h1']

/-- The class of an object is the sum of the classes of the images of complementary idempotents. -/
theorem of_idemImage_add {B : C} (e f : B ⟶ B) (h : e + f = 𝟙 B) (he : e ≫ e = e) (hf : f ≫ f = f) :
    (SplitK0.of (idemImage e he) + SplitK0.of (idemImage f hf) : SplitK0.{w} C) = SplitK0.of B := by
  obtain ⟨F, ι, π, h1, h2⟩ := IsIdempotentComplete.idempotents_split B e he
  obtain ⟨F', ι', π', h1', h2'⟩ := IsIdempotentComplete.idempotents_split B f hf
  rw [of_idemImage he h1 h2, of_idemImage hf h1' h2', ← SplitK0.of_biprod]
  have h3 : e ≫ f = 0 := by
    have : e ≫ (e + f) = e := by rw [h, Category.comp_id]
    rwa [Preadditive.comp_add, he, add_eq_left] at this
  have h4 : f ≫ e = 0 := by
    have : (e + f) ≫ e = e := by rw [h, Category.id_comp]
    rwa [Preadditive.add_comp, he, add_eq_left] at this
  have h5 : ι ≫ π' = 0 := by
    calc _ = ι ≫ (π ≫ ι) ≫ (π' ≫ ι') ≫ π' := by
          simp only [Category.assoc, h1', reassoc_of% h1, Category.comp_id]
      _ = 0 := by rw [h2, h2', ← Category.assoc e, h3, zero_comp, comp_zero]
  have h6 : ι' ≫ π = 0 := by
    calc _ = ι' ≫ (π' ≫ ι') ≫ (π ≫ ι) ≫ π := by
          simp only [Category.assoc, h1, reassoc_of% h1', Category.comp_id]
      _ = 0 := by rw [h2, h2', ← Category.assoc f, h4, zero_comp, comp_zero]
  refine SplitK0.of_congr ⟨biprod.desc ι ι', biprod.lift π π', ?_, ?_⟩
  · refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;>
      simp [h1, h1', h5, h6]
  · rw [biprod.lift_desc, h2, h2', h]

theorem of_idemImage_zero {B : C} (e : B ⟶ B) (he : e ≫ e = e) (h : e = 0) :
    (SplitK0.of (idemImage e he) : SplitK0.{w} C) = 0 := by
  obtain ⟨F, ι, π, h1, h2⟩ := IsIdempotentComplete.idempotents_split B e he
  rw [of_idemImage he h1 h2]
  refine SplitK0.of_eq_zero_of_isZero ((IsZero.iff_id_eq_zero F).2 ?_)
  calc 𝟙 F = ι ≫ (π ≫ ι) ≫ π := by simp only [Category.assoc, h1, Category.comp_id]
    _ = 0 := by rw [h2, h, zero_comp, comp_zero]

/-- **The alternating sum of the classes of a contractible complex is zero.** -/
theorem sum_of_contraction (B : ℕ → C) (a : ∀ i, B i ⟶ B (i + 1)) (b : ∀ i, B (i + 1) ⟶ B i)
    (N : ℕ) (h0 : a 0 ≫ b 0 = 𝟙 _) (h : ∀ i, b i ≫ a i + a (i + 1) ≫ b (i + 1) = 𝟙 _)
    (haa : ∀ i, a i ≫ a (i + 1) = 0) (hN : a N = 0) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i • (SplitK0.of (B i) : SplitK0.{w} C) = 0 := by
  have h1 (i : ℕ) : b i ≫ a i = 𝟙 _ - a (i + 1) ≫ b (i + 1) := eq_sub_of_add_eq (h i)
  have he (i : ℕ) : (a i ≫ b i) ≫ a i ≫ b i = a i ≫ b i := by
    cases i with
    | zero => rw [h0, Category.id_comp]
    | succ i =>
      have h2 : (a (i + 1) ≫ b (i + 1)) ≫ a (i + 1) = a (i + 1) := by
        rw [← sub_eq_iff_eq_add'.2 (h i).symm, Preadditive.sub_comp, Category.id_comp,
          Category.assoc, haa, comp_zero, sub_zero]
      rw [← Category.assoc, h2]
  have hf (i : ℕ) : (b i ≫ a i) ≫ b i ≫ a i = b i ≫ a i := by
    have h3 (p : B (i + 1) ⟶ B (i + 1)) (hp : p ≫ p = p) : (𝟙 _ - p) ≫ (𝟙 _ - p) = 𝟙 _ - p := by
      rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, hp,
        sub_self, sub_zero]
    rw [h1]
    exact h3 _ (he (i + 1))
  have key (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i • (SplitK0.of (B i) : SplitK0.{w} C) =
      (-1 : ℤ) ^ n • SplitK0.of (idemImage (a n ≫ b n) (he n)) := by
    induction n with
    | zero =>
      refine (Finset.sum_range_one _).trans ((one_smul _ _).trans (Eq.trans ?_
        (one_smul _ _).symm))
      exact (of_idemImage (he 0) (Category.id_comp (𝟙 (B 0)))
        ((Category.id_comp _).trans h0.symm)).symm
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← of_idemImage_add _ _ (h n) (hf n) (he (n + 1)),
        of_idemImage_comm _ _ (he n) (hf n), pow_succ, mul_neg_one, neg_smul, neg_smul, smul_add]
      abel
  rw [key, of_idemImage_zero _ _ (by rw [hN, zero_comp]), smul_zero]

end Telescope

/-! ### Exterior powers -/

namespace ExteriorKoszul

open ExteriorAlgebra (exteriorPower)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open CliffordAlgebra in
theorem contractLeft_mem (d : Module.Dual ℂ V) (i : ℕ) {x : ExteriorAlgebra ℂ V}
    (hx : x ∈ ⋀[ℂ]^(i + 1) V) :
    contractLeft (Q := (0 : QuadraticForm ℂ V)) d x ∈ ⋀[ℂ]^i V := by
  induction i generalizing x with
  | zero =>
    rw [zero_add, exteriorPower, pow_one] at hx
    obtain ⟨v, rfl⟩ := hx
    rw [show ExteriorAlgebra.ι ℂ v = CliffordAlgebra.ι 0 v from rfl, contractLeft_ι, exteriorPower,
      pow_zero]
    exact Submodule.algebraMap_mem _
  | succ i ih =>
    rw [exteriorPower, pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha y hy =>
      obtain ⟨v, rfl⟩ := ha
      rw [show ExteriorAlgebra.ι ℂ v = CliffordAlgebra.ι 0 v from rfl, contractLeft_ι_mul]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) ?_
      rw [exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨v, rfl⟩ (ih hy)
    | add y _ z _ hy hz =>
      rw [map_add]
      exact Submodule.add_mem _ hy hz

theorem ι_mul_mem (v : V) (i : ℕ) {x : ExteriorAlgebra ℂ V} (hx : x ∈ ⋀[ℂ]^i V) :
    ExteriorAlgebra.ι ℂ v * x ∈ ⋀[ℂ]^(i + 1) V := by
  rw [exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul ⟨v, rfl⟩ hx

variable (V) in
/-- The multiplication `x ↦ v ∧ x` from `Λⁱ V` to `Λⁱ⁺¹ V`, as a linear function of `v`. -/
def wedge (i : ℕ) : V →ₗ[ℂ] (⋀[ℂ]^i V →ₗ[ℂ] ⋀[ℂ]^(i + 1) V) where
  toFun v := (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)).restrict fun _ hx ↦ ι_mul_mem v i hx
  map_add' v w := LinearMap.ext fun x ↦ Subtype.ext (by
    change ExteriorAlgebra.ι ℂ (v + w) * x.1 =
      ExteriorAlgebra.ι ℂ v * x.1 + ExteriorAlgebra.ι ℂ w * x.1
    rw [map_add, add_mul])
  map_smul' c v := LinearMap.ext fun x ↦ Subtype.ext (by
    change ExteriorAlgebra.ι ℂ (c • v) * x.1 = c • (ExteriorAlgebra.ι ℂ v * x.1)
    rw [map_smul, smul_mul_assoc])

theorem coe_wedge (i : ℕ) (v : V) (x : ⋀[ℂ]^i V) :
    (wedge V i v x : ExteriorAlgebra ℂ V) = ExteriorAlgebra.ι ℂ v * x := rfl

variable (V) in
/-- The contraction `x ↦ d ⌋ x` from `Λⁱ⁺¹ V` to `Λⁱ V`, as a linear function of `d`. -/
def contract (i : ℕ) : Module.Dual ℂ V →ₗ[ℂ] (⋀[ℂ]^(i + 1) V →ₗ[ℂ] ⋀[ℂ]^i V) where
  toFun d := (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) d).restrict
    fun _ hx ↦ contractLeft_mem d i hx
  map_add' d d' := LinearMap.ext fun x ↦ Subtype.ext (by
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) (d + d') x.1 =
      CliffordAlgebra.contractLeft d x.1 + CliffordAlgebra.contractLeft d' x.1
    rw [map_add, LinearMap.add_apply])
  map_smul' c d := LinearMap.ext fun x ↦ Subtype.ext (by
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) (c • d) x.1 =
      c • CliffordAlgebra.contractLeft d x.1
    rw [map_smul, LinearMap.smul_apply])

theorem coe_contract (i : ℕ) (d : Module.Dual ℂ V) (x : ⋀[ℂ]^(i + 1) V) :
    (contract V i d x : ExteriorAlgebra ℂ V) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) d x.1 := rfl

theorem wedge_wedge (i : ℕ) (v : V) (x : ⋀[ℂ]^i V) : wedge V (i + 1) v (wedge V i v x) = 0 := by
  refine Subtype.ext ?_
  rw [coe_wedge, coe_wedge, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  rfl

theorem contract_wedge_zero (d : Module.Dual ℂ V) (v : V) (x : ⋀[ℂ]^0 V) :
    contract V 0 d (wedge V 0 v x) = d v • x := by
  refine Subtype.ext ?_
  have h0 : (⋀[ℂ]^0 V : Submodule ℂ (ExteriorAlgebra ℂ V)) = 1 := pow_zero _
  have hx : x.1 ∈ (1 : Submodule ℂ (ExteriorAlgebra ℂ V)) := h0 ▸ x.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 hx
  rw [coe_contract, coe_wedge]
  refine (CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ V)) d v x.1).trans ?_
  rw [← hc]
  have h : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) d
      (algebraMap ℂ (ExteriorAlgebra ℂ V) c) = 0 :=
    CliffordAlgebra.contractLeft_algebraMap (Q := 0) d c
  rw [h, mul_zero, sub_zero]
  exact congrArg (d v • ·) hc

theorem contract_wedge_add (i : ℕ) (d : Module.Dual ℂ V) (v : V) (x : ⋀[ℂ]^(i + 1) V) :
    wedge V i v (contract V i d x) + contract V (i + 1) d (wedge V (i + 1) v x) = d v • x := by
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_wedge, coe_contract, coe_contract, coe_wedge]
  refine (congrArg (_ + ·)
    (CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ V)) d v x.1)).trans ?_
  exact add_sub_cancel _ _

theorem map_wedge (i : ℕ) (f : V →ₗ[ℂ] V) (v : V) (x : ⋀[ℂ]^i V) :
    exteriorPower.map (i + 1) f (wedge V i v x) = wedge V i (f v) (exteriorPower.map i f x) := by
  refine Subtype.ext ?_
  rw [exteriorPower.coe_map, coe_wedge, coe_wedge, map_mul, ExteriorAlgebra.map_apply_ι,
    exteriorPower.coe_map]

theorem map_contractLeft (f : V →ₗ[ℂ] V) (d d' : Module.Dual ℂ V) (h : ∀ v, d' (f v) = d v)
    (x : ExteriorAlgebra ℂ V) :
    ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) d x) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) d' (ExteriorAlgebra.map f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero]
    refine Eq.symm ((congrArg _ ((ExteriorAlgebra.map f).commutes r)).trans ?_)
    exact CliffordAlgebra.contractLeft_algebraMap (Q := 0) d' r
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul x v hx =>
    have h1 (y : ExteriorAlgebra ℂ V) (v : V) : ExteriorAlgebra.map f (CliffordAlgebra.ι 0 v * y) =
        CliffordAlgebra.ι 0 (f v) * ExteriorAlgebra.map f y :=
      (map_mul _ _ _).trans (congrArg (· * _) (ExteriorAlgebra.map_apply_ι f v))
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, h1, h1, hx]
    refine Eq.trans ?_ (CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ V)) d' (f v)
      (ExteriorAlgebra.map f x)).symm
    rw [h]

theorem map_contract (i : ℕ) (f : V →ₗ[ℂ] V) (d d' : Module.Dual ℂ V) (h : ∀ v, d' (f v) = d v)
    (x : ⋀[ℂ]^(i + 1) V) : exteriorPower.map i f (contract V i d x) =
      contract V i d' (exteriorPower.map (i + 1) f x) := by
  refine Subtype.ext ?_
  rw [exteriorPower.coe_map, coe_contract, coe_contract, exteriorPower.coe_map]
  exact map_contractLeft f d d' h x.1

end ExteriorKoszul

end TopComb
