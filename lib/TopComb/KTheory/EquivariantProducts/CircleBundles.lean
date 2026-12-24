module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import TopComb.KTheory.EquivariantPairs.ConeExactness
public import TopComb.KTheory.EquivariantPairs.NearIdempotents
public import TopComb.KTheory.EquivariantPairs.TrivialDecomposition

/-!
# Equivariant bundles on the circle with trivial action

Let `G` be a finite group and let `q : [0, 1] → Y` be the quotient map which identifies the two end
points of the interval, on which `G` acts trivially. A class in `K_G(Y)` which restricts to zero at
the base point is zero (`TopComb.BurnsideRing.eq_zero_of_interval_collapse`).

The reason is that the group of automorphisms of a complex representation `V` is path connected
(`TopComb.BurnsideRing.exists_automorphism_path`): for an automorphism `g` the elements
`1 + z(g - 1)` are automorphisms for all but finitely many complex numbers `z`. A bundle on `Y`
becomes a product bundle `[0, 1] × V` on the interval, the identification of its fibres over the end
points is an automorphism `g` of `V`, and a path from `1` to `g` gives an isomorphism with the
product bundle `Y × V` (`TopComb.BurnsideRing.nonempty_iso_trivial_of_interval`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology unitInterval
open scoped Classical

namespace TopComb

/-! ### Paths of invertible matrices -/

/-- The complex numbers `z` for which `1 + zM` is not invertible form a finite set. -/
theorem finite_det_one_add_smul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : {z : ℂ | (1 + z • M).det = 0}.Finite := by
  let p : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det
  have hp (z : ℂ) : p.eval z = (1 + z • M).det := by
    change Polynomial.evalRingHom z _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite (Polynomial.eval z)]
    exact mul_comm _ _
  have h0 : p ≠ 0 := fun h ↦ by
    have h1 := hp 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine (p.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def, hp]
  exact hz

/-- For an invertible matrix `1 + M` there is a path `z` in the complex numbers from `0` to `1` with
`1 + z(t)M` invertible for all `t`. -/
theorem exists_path_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (hM : (1 + M).det ≠ 0) :
    ∃ z : C(I, ℂ), z 0 = 0 ∧ z 1 = 1 ∧ ∀ t, (1 + z t • M).det ≠ 0 := by
  have h := (finite_det_one_add_smul_eq_zero M).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  obtain ⟨γ, hγ⟩ := h.joinedIn 0 (by simp) 1 (by simpa using hM)
  exact ⟨γ.toContinuousMap, γ.source, γ.target, hγ⟩

namespace BurnsideRing

universe u v w

variable {G : Type u} [Group G]

open ContinuousBundle

/-! ### Automorphisms of representations -/

/-- **The automorphisms of a complex representation are connected by paths**: for an automorphism
`g` of `V` there is an automorphism of the product bundle on the interval whose values at the end
points are `1` and `g`. -/
theorem exists_automorphism_path {V : FDRep ℂ G} (g : V ⟶ V) [IsIso g] :
    ∃ γ : (trivial G (TrivialGSpace G I)).obj V ⟶ (trivial G (TrivialGSpace G I)).obj V,
      IsIso γ ∧ valueHom γ 0 = 𝟙 V ∧ valueHom γ 1 = g := by
  let m : V.V ⟶ V.V := g.hom - 𝟙 _
  have hg : IsIso g.hom := inferInstanceAs (IsIso ((Action.forget _ _).map g))
  have hdet : (1 + Regular.matrix V.V m).det ≠ 0 := by
    have h1 : 1 + Regular.matrix V.V m = Regular.matrix V.V g.hom := by
      rw [map_sub, Regular.matrix_id, add_sub_cancel]
    have h2 := Regular.matrix_comp V.V g.hom (inv g.hom)
    rw [IsIso.hom_inv_id, Regular.matrix_id] at h2
    rw [h1]
    intro h3
    have h4 := congrArg Matrix.det h2
    rw [Matrix.det_one, Matrix.det_mul, h3, mul_zero] at h4
    exact one_ne_zero h4
  obtain ⟨z, hz0, hz1, hz⟩ := exists_path_det_ne_zero _ hdet
  let f : TrivialGSpace G I → (V.V ⟶ V.V) := fun t ↦ 𝟙 _ + z t • m
  have hf (h : G) (t : TrivialGSpace G I) : actionHom V h ≫ f (h • t) = f t ≫ actionHom V h := by
    have h1 : actionHom V h ≫ g.hom = g.hom ≫ actionHom V h := g.comm h
    change actionHom V h ≫ (𝟙 _ + z t • m) = (𝟙 _ + z t • m) ≫ actionHom V h
    rw [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Preadditive.comp_sub, Preadditive.sub_comp, h1, Category.id_comp, Category.comp_id]
  have hc : MatrixContinuous f :=
    (MatrixContinuous.const (𝟙 _)).add (MatrixContinuous.smul_fun z.continuous (.const m))
  let γ : (trivial G (TrivialGSpace G I)).obj V ⟶ (trivial G (TrivialGSpace G I)).obj V :=
    ⟨homOfFun f hf, fun l ↦ (hc l).congr fun t ↦ congrArg l
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  have hγ (t : I) : onFibre γ (t : TrivialGSpace G I) = f t := rfl
  refine ⟨γ, isIso_of_endDet _ fun t ↦ ?_, ?_, ?_⟩
  · have h1 : fibreMap (extendEnd γ) t = f t := by
      have h2 : 𝟙 V.V ≫ f t ≫ 𝟙 V.V + (𝟙 V.V - 𝟙 V.V ≫ 𝟙 V.V) = f t := by
        rw [Category.id_comp, Category.comp_id, Category.comp_id, sub_self, add_zero]
      exact h2
    have h2 : endDet γ t = (Regular.matrix V.V (f t)).det :=
      congrArg (fun k ↦ (Regular.matrix V.V k).det) h1
    rw [h2, map_add, map_smul, Regular.matrix_id]
    exact hz t
  · refine Action.hom_ext _ _ ((hγ 0).trans ?_)
    change 𝟙 _ + z 0 • m = 𝟙 _
    rw [hz0, zero_smul, add_zero]
  · refine Action.hom_ext _ _ ((hγ 1).trans ?_)
    change 𝟙 _ + z 1 • m = g.hom
    rw [hz1, one_smul, add_sub_cancel]

/-! ### Bundles on the circle -/

section Circle

variable {Y : Type v} [TopologicalSpace Y] [MulAction G Y] {q : TrivialGSpace G I →[G] Y} {y₀ : Y}
  (hq : IsCollapse q ({0, 1} : Set I) y₀)

include hq in
/-- A bundle on the circle `Y = [0, 1]/{0, 1}` with trivial action whose pullback to the interval is
the product bundle with fibre `V` is isomorphic to the product bundle with fibre `V`. -/
theorem nonempty_iso_trivial_of_interval (E : ContinuousBundle G Y) (V : FDRep ℂ G)
    (e : (pull q hq.isQuotientMap.continuous).obj E ≅ (trivial G (TrivialGSpace G I)).obj V) :
    Nonempty (E ≅ (trivial G Y).obj V) := by
  let P := pull q hq.isQuotientMap.continuous
  let T := trivial G (TrivialGSpace G I)
  let a : T.obj V ⟶ T.obj E.ambient := e.inv ≫ P.map E.inclusion
  let b : T.obj E.ambient ⟶ T.obj V := P.map E.projection ≫ e.hom
  have h1 : P.map E.inclusion ≫ P.map E.projection = 𝟙 _ :=
    (P.map_comp _ _).symm.trans ((congrArg P.map E.inclusion_projection).trans (P.map_id E))
  have hab : a ≫ b = 𝟙 _ := by
    change (e.inv ≫ P.map E.inclusion) ≫ P.map E.projection ≫ e.hom = _
    rw [Category.assoc, reassoc_of% h1, e.inv_hom_id]
  let N : (trivial G Y).obj E.ambient ⟶ (trivial G Y).obj E.ambient := E.projection ≫ E.inclusion
  have hba : b ≫ a = P.map N := by
    change (P.map E.projection ≫ e.hom) ≫ e.inv ≫ P.map E.inclusion = _
    rw [Category.assoc, e.hom_inv_id_assoc]
    exact (P.map_comp _ _).symm
  have hq01 : q (0 : I) = q (1 : I) :=
    (hq.map_eq _ (.inl rfl)).trans (hq.map_eq _ (.inr rfl)).symm
  -- the values at the end points
  let A (t : I) : V ⟶ E.ambient := valueHom a t
  let B (t : I) : E.ambient ⟶ V := valueHom b t
  have hAB (t : I) : A t ≫ B t = 𝟙 V :=
    Action.hom_ext _ _ (congrArg (fun u ↦ onFibre (X := TrivialGSpace G I) u t) hab)
  have hBA : B 0 ≫ A 0 = B 1 ≫ A 1 := by
    refine Action.hom_ext _ _ ?_
    refine (congrArg (fun u ↦ onFibre (X := TrivialGSpace G I) u (0 : I)) hba).trans (Eq.trans ?_
      (congrArg (fun u ↦ onFibre (X := TrivialGSpace G I) u (1 : I)) hba).symm)
    exact (ambientFun_trivial N _).symm.trans
      ((congrArg (ambientFun N) hq01).trans (ambientFun_trivial N _))
  let g : V ⟶ V := A 1 ≫ B 0
  let g' : V ⟶ V := A 0 ≫ B 1
  have hg : g ≫ g' = 𝟙 V := by
    change (A 1 ≫ B 0) ≫ A 0 ≫ B 1 = _
    rw [Category.assoc, ← Category.assoc (B 0), hBA, Category.assoc, ← Category.assoc (A 1), hAB,
      Category.id_comp]
  have hg' : g' ≫ g = 𝟙 V := by
    change (A 0 ≫ B 1) ≫ A 1 ≫ B 0 = _
    rw [Category.assoc, ← Category.assoc (B 1), ← hBA, Category.assoc, ← Category.assoc (A 0), hAB,
      Category.id_comp]
  have : IsIso g := ⟨g', hg, hg'⟩
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_automorphism_path g
  have hi (t : I) : valueHom (inv γ) t ≫ valueHom γ t = 𝟙 V :=
    Action.hom_ext _ _ (congrArg (fun u ↦ onFibre (X := TrivialGSpace G I) u t)
      (IsIso.inv_hom_id γ))
  have hi0 : valueHom (inv γ) 0 = 𝟙 V := by
    have h2 := hi 0
    rwa [hγ0, Category.comp_id] at h2
  have hi1 : valueHom (inv γ) 1 = g' := by
    have h2 := congrArg (· ≫ g') (hi 1)
    simpa only [hγ1, Category.assoc, hg, Category.comp_id, Category.id_comp] using h2
  -- the corrected isomorphism is compatible with the identification of the end points
  have key {U W : FDRep ℂ G} (u : T.obj U ⟶ T.obj W) (hu : valueHom u 0 = valueHom u 1)
      (x x' : TrivialGSpace G I) (h : q x = q x') : ambientFun u x = ambientFun u x' := by
    rw [ambientFun_trivial, ambientFun_trivial]
    have h3 : onFibre (X := TrivialGSpace G I) u (0 : I) =
        onFibre (X := TrivialGSpace G I) u (1 : I) :=
      congrArg Action.Hom.hom hu
    rcases hq.eq_of_map_eq x x' h with rfl | ⟨rfl | rfl, rfl | rfl⟩
    exacts [rfl, rfl, h3, h3.symm, rfl]
  obtain ⟨α, hα⟩ := exists_pull_map_eq_of_quotient hq.isQuotientMap (inv γ ≫ a) <| key _ <| by
    change valueHom (inv γ) 0 ≫ A 0 = valueHom (inv γ) 1 ≫ A 1
    rw [hi0, hi1, Category.id_comp]
    change _ = (A 0 ≫ B 1) ≫ A 1
    rw [Category.assoc, ← hBA, ← Category.assoc, hAB, Category.id_comp]
  obtain ⟨β, hβ⟩ := exists_pull_map_eq_of_quotient hq.isQuotientMap (b ≫ γ) <| key _ <| by
    change B 0 ≫ valueHom γ 0 = B 1 ≫ valueHom γ 1
    rw [hγ0, hγ1, Category.comp_id]
    change _ = B 1 ≫ A 1 ≫ B 0
    rw [← Category.assoc, ← hBA, Category.assoc, hAB, Category.comp_id]
  have hαβ : α ≫ β = 𝟙 _ := pull_map_injective hq.isQuotientMap <| by
    refine (P.map_comp α β).trans ((congrArg₂ (fun m n ↦ m ≫ n) hα hβ).trans ?_)
    have h3 : (inv γ ≫ a) ≫ b ≫ γ = 𝟙 (T.obj V) := by
      rw [Category.assoc, reassoc_of% hab, IsIso.inv_hom_id]
    exact h3.trans (P.map_id ((trivial G Y).obj V)).symm
  have hβα : β ≫ α = N := pull_map_injective hq.isQuotientMap <| by
    refine (P.map_comp β α).trans ((congrArg₂ (fun m n ↦ m ≫ n) hβ hα).trans ?_)
    have h3 : (b ≫ γ) ≫ inv γ ≫ a = b ≫ a := by
      rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact h3.trans hba
  exact ⟨splittingIso E.inclusion_projection rfl hαβ hβα⟩

include hq in
/-- **Classes on the circle.** Let `G` act trivially on the circle `Y = [0, 1]/{0, 1}`. An element
of `K_G(Y)` which restricts to zero at the base point is zero. -/
theorem eq_zero_of_interval_collapse (y : ContinuousK G Y) (b : PUnit.{1} →[G] Y)
    (hbc : Continuous b) (hb : b PUnit.unit = y₀) (hy : pullContinuousK b hbc y = 0) : y = 0 := by
  obtain ⟨E, V, rfl⟩ := continuousK_exists_bundle_sub_product y
  have hc := hq.isQuotientMap.continuous
  -- the interval is contractible
  let μ (s : I) (t : TrivialGSpace G I) : TrivialGSpace G I := HMul.hMul (α := I) (β := I) s t
  let F (s : I) : TrivialGSpace G I →[G] Y := ⟨fun t ↦ q (μ s t), fun g t ↦ q.map_smul g _⟩
  have hF : Continuous fun p : I × TrivialGSpace G I ↦ F p.1 p.2 :=
    hc.comp (continuous_mul (M := I))
  let c : TrivialGSpace G I →[G] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  have h0 : F 0 = b.comp c := MulActionHom.ext fun t ↦
    ((congrArg q (zero_mul (M₀ := I) t)).trans (hq.map_eq _ (.inl rfl))).trans hb.symm
  have h1 : F 1 = q := MulActionHom.ext fun t ↦ congrArg q (one_mul (M := I) t)
  have hcongr {f f' : TrivialGSpace G I →[G] Y} (h : f = f') (hf : Continuous f)
      (hf' : Continuous f') (x : ContinuousK G Y) :
      pullContinuousK f hf x = pullContinuousK f' hf' x := by
    subst h
    rfl
  have h2 (x : ContinuousK G Y) (hx : pullContinuousK b hbc x = 0) :
      pullContinuousK q hc x = 0 := by
    have h3 := DFunLike.congr_fun (pullContinuousK_homotopy F hF 0 1) x
    have h4 := hcongr h0 (continuous_slice F hF 0) (hbc.comp continuous_const) x
    rw [pullContinuousK_comp c continuous_const b hbc, hx, map_zero] at h4
    exact (hcongr h1 (continuous_slice F hF 1) hc x).symm.trans (h3.symm.trans h4)
  have h3 := h2 _ hy
  rw [productBundleK_of, map_sub, sub_eq_zero] at h3
  obtain ⟨W, ⟨u⟩⟩ := exists_iso_pull_add q hc E ((trivial G Y).obj V) h3
  have := preservesBinaryBiproducts_of_preservesBiproducts (pull q hc)
  have := preservesBinaryBiproducts_of_preservesBiproducts (trivial G (TrivialGSpace G I))
  let T := trivial G (TrivialGSpace G I)
  let e : (pull q hc).obj (E ⊞ (trivial G Y).obj W) ≅ T.obj (V ⊞ W) :=
    (pull q hc).mapBiprod _ _ ≪≫ (show _ ≅ T.obj V ⊞ T.obj W from u) ≪≫ (T.mapBiprod V W).symm
  obtain ⟨h4⟩ := nonempty_iso_trivial_of_interval hq _ _ e
  have h5 := SplitK0.of_congr h4
  rw [SplitK0.of_biprod, ← productBundleK_of, ← productBundleK_of, SplitK0.of_biprod, map_add] at h5
  rw [add_right_cancel h5, sub_self]

end Circle

end BurnsideRing

end TopComb
