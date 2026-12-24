module

public import TopComb.Cohomology.ReducedPower.Shift
public import Mathlib.LinearAlgebra.Multilinear.Curry

@[expose] public section

/-!
# Multilinear and nonlinear operations on cocycles

* `ReducedPower.multi V M ι`: the cosimplicial module of the multilinear maps `(V m)^ι → M m`.
* `ReducedPower.concentrated_multi_cocycles`: for `V = cocycles F k` and `N = |ι|` its cohomology is
  concentrated in degree `N * k + n` if the one of `M` is concentrated in degree `n`.
* `ReducedPower.exactAt_multi_cochains`: for `V = cochains F k` and `ι` nonempty its cohomology
  vanishes.
* `ReducedPower.relabel`: the permutations of `ι` act on the multilinear operations.
* `ReducedPower.functions V M`: the cosimplicial module of all functions `V m → M m`, and
  `ReducedPower.diag`, the restriction of multilinear maps to the diagonal.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

variable {F : Type} [CommRing F]

/-- **The cosimplicial module of multilinear maps** `(V m)^ι → M m`. -/
abbrev multi (V : SimplicialModule F) (M : CosimplicialModule F) (ι : Type) :
    CosimplicialModule F where
  obj m := MultilinearMap (RingHom.id F) (fun _ : ι => V.obj m) (M.obj m)
  map f :=
    { toFun := fun φ => (M.map f).compMultilinearMap (φ.compLinearMap fun _ => V.map f)
      map_add' := fun φ ψ => MultilinearMap.ext fun x => map_add (M.map f) _ _
      map_smul' := fun r φ => MultilinearMap.ext fun x => map_smul (M.map f) _ _ }
  map_id φ := MultilinearMap.ext fun x => by
    change M.map OrderHom.id (φ fun i => V.map OrderHom.id (x i)) = φ x
    simp only [M.map_id, V.map_id]
  map_comp f g φ := MultilinearMap.ext fun x => by
    change M.map (f.comp g) (φ fun i => V.map (f.comp g) (x i)) =
      M.map f (M.map g (φ fun i => V.map g (V.map f (x i))))
    simp only [M.map_comp, V.map_comp]

variable {V : SimplicialModule F} {M : CosimplicialModule F} {ι κ : Type}

theorem multi_map_apply {m n : ℕ} (f : Cell m n)
    (φ : MultilinearMap (RingHom.id F) (fun _ : ι => V.obj m) (M.obj m)) (x : ι → V.obj n) :
    (multi V M ι).map f φ x = M.map f (φ fun i => V.map f (x i)) :=
  rfl

theorem multi_d_apply {m : ℕ} (φ : MultilinearMap (RingHom.id F) (fun _ : ι => V.obj m) (M.obj m))
    (x : ι → V.obj (m + 1)) :
    (multi V M ι).d m φ x =
      ∑ j ∈ range (m + 2), (-1 : F) ^ j • M.map (face m j) (φ fun i => V.map (face m j) (x i)) := by
  rw [CosimplicialModule.d_apply, sum_apply]
  rfl

/-- **Currying** is an isomorphism of cosimplicial modules. -/
def curry (V : SimplicialModule F) (M : CosimplicialModule F) (n : ℕ) :
    CosimplicialModule.Hom (multi V M (Fin (n + 1))) (hom V (multi V M (Fin n))) where
  app m :=
    { toFun := fun φ => φ.curryLeft
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality {m n'} f φ := LinearMap.ext fun x => MultilinearMap.ext fun y => by
    change M.map f (φ fun i => V.map f (Fin.cons (α := fun _ => V.obj n') x y i)) =
      M.map f (φ (Fin.cons (α := fun _ => V.obj m) (V.map f x) fun i => V.map f (y i)))
    refine congrArg _ (congrArg φ (funext fun i => ?_))
    refine Fin.cases rfl (fun _ => rfl) i

/-- The inverse of currying. -/
def uncurry (V : SimplicialModule F) (M : CosimplicialModule F) (n : ℕ) :
    CosimplicialModule.Hom (hom V (multi V M (Fin n))) (multi V M (Fin (n + 1))) where
  app _ :=
    { toFun := fun φ => φ.uncurryLeft
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ := rfl

/-- The multilinear operations in no variable. -/
def ofEmpty (V : SimplicialModule F) (M : CosimplicialModule F) :
    CosimplicialModule.Hom M (multi V M (Fin 0)) where
  app m := (MultilinearMap.constLinearEquivOfIsEmpty (S := F) (R₂ := F) (σ₁₂ := RingHom.id F)
    (M₁ := fun _ : Fin 0 => V.obj m) (N₂ := M.obj m)).toLinearMap
  naturality _ _ := rfl

/-- The value of an operation in no variable. -/
def toEmpty (V : SimplicialModule F) (M : CosimplicialModule F) :
    CosimplicialModule.Hom (multi V M (Fin 0)) M where
  app m := (MultilinearMap.constLinearEquivOfIsEmpty (S := F) (R₂ := F) (σ₁₂ := RingHom.id F)
    (M₁ := fun _ : Fin 0 => V.obj m) (N₂ := M.obj m)).symm.toLinearMap
  naturality {m n} f φ := by
    change M.map f (φ fun i => V.map f ((0 : Fin 0 → V.obj n) i)) = M.map f (φ 0)
    exact congrArg _ (congrArg φ (Subsingleton.elim _ _))

/-- **Renaming the variables** along a bijection. -/
def rename (V : SimplicialModule F) (M : CosimplicialModule F) (e : ι ≃ κ) :
    CosimplicialModule.Hom (multi V M ι) (multi V M κ) where
  app _ :=
    { toFun := fun φ => φ.domDomCongr e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ := rfl

theorem rename_apply (e : ι ≃ κ) {m : ℕ} (φ : (multi V M ι).obj m) (x : κ → V.obj m) :
    (rename V M e).app m φ x = φ fun i => x (e i) :=
  rfl

theorem rename_rename_symm (e : ι ≃ κ) (m : ℕ) (φ : (multi V M κ).obj m) :
    (rename V M e).app m ((rename V M e.symm).app m φ) = φ :=
  MultilinearMap.ext fun x => congrArg φ (funext fun i => congrArg x (e.apply_symm_apply i))

/-- **The multilinear operations on cochains are acyclic.** -/
theorem exactAt_multi_cochains [Fintype ι] [Nonempty ι] (k : ℕ) (M : CosimplicialModule F)
    (m : ℕ) : (multi (cochains F k) M ι).ExactAt m := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  refine CosimplicialModule.ExactAt.of_iso (rename _ M (Fintype.equivFinOfCardEq hn).symm)
    (rename _ M (Fintype.equivFinOfCardEq hn)) (rename_rename_symm _) ?_
  exact CosimplicialModule.ExactAt.of_iso (uncurry _ M n) (curry _ M n)
    (fun m φ => MultilinearMap.uncurry_curryLeft φ) (exactAt_hom_cochains k _ m)

section Field

variable {F : Type} [Field F]

theorem concentrated_multi_cocycles_fin (k : ℕ) {n : ℕ} {M : CosimplicialModule F}
    (h : M.Concentrated n) (N : ℕ) :
    (multi (cocycles F k) M (Fin N)).Concentrated (N * k + n) := by
  induction N with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact h.of_iso (ofEmpty _ M) (toEmpty _ M) fun m φ => LinearEquiv.apply_symm_apply _ _
  | succ N ih =>
    rw [show (N + 1) * k + n = k + (N * k + n) by ring]
    exact (concentrated_hom_cocycles ih k).of_iso (uncurry _ M N) (curry _ M N)
      fun m φ => MultilinearMap.uncurry_curryLeft φ

/-- **The cohomology of the multilinear operations on `k`-cocycles** is concentrated in one
degree. -/
theorem concentrated_multi_cocycles [Fintype ι] (k : ℕ) {n N : ℕ} {M : CosimplicialModule F}
    (h : M.Concentrated n) (hN : Fintype.card ι = N) :
    (multi (cocycles F k) M ι).Concentrated (N * k + n) :=
  (concentrated_multi_cocycles_fin k h N).of_iso (rename _ M (Fintype.equivFinOfCardEq hN).symm)
    (rename _ M (Fintype.equivFinOfCardEq hN)) (rename_rename_symm _)

end Field

/-! ### Functions -/

/-- **The cosimplicial module of all functions** `V m → M m`. -/
abbrev functions (V : SimplicialModule F) (M : CosimplicialModule F) : CosimplicialModule F where
  obj m := V.obj m → M.obj m
  map f :=
    { toFun := fun Θ x => M.map f (Θ (V.map f x))
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  map_id Θ := funext fun x => by
    change M.map OrderHom.id (Θ (V.map OrderHom.id x)) = Θ x
    rw [M.map_id, V.map_id]
  map_comp f g Θ := funext fun x => by
    change M.map (f.comp g) (Θ (V.map (f.comp g) x)) = M.map f (M.map g (Θ (V.map g (V.map f x))))
    rw [M.map_comp, V.map_comp]

theorem functions_d_apply {m : ℕ} (Θ : V.obj m → M.obj m) (x : V.obj (m + 1)) :
    (functions V M).d m Θ x =
      ∑ j ∈ range (m + 2), (-1 : F) ^ j • M.map (face m j) (Θ (V.map (face m j) x)) := by
  rw [CosimplicialModule.d_apply, Finset.sum_apply]
  rfl

/-- **Natural maps** of simplicial modules. -/
structure SimplicialModule.Hom (V W : SimplicialModule F) where
  /-- The map in degree `m`. -/
  app : ∀ m, V.obj m →ₗ[F] W.obj m
  naturality : ∀ {m n : ℕ} (f : Cell m n) (x : V.obj n), app m (V.map f x) = W.map f (app n x)

/-- **The product** of simplicial modules. -/
abbrev SimplicialModule.prod (V W : SimplicialModule F) : SimplicialModule F where
  obj m := V.obj m × W.obj m
  map f := (V.map f).prodMap (W.map f)
  map_id _ := Prod.ext (V.map_id _) (W.map_id _)
  map_comp f g _ := Prod.ext (V.map_comp f g _) (W.map_comp f g _)

/-- **Substitution of a natural family of tuples** into multilinear operations. -/
def evaluate {V W : SimplicialModule F} (M : CosimplicialModule F)
    (s : ι → SimplicialModule.Hom W V) :
    CosimplicialModule.Hom (multi V M ι) (functions W M) where
  app m :=
    { toFun := fun φ x => φ fun i => (s i).app m x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality f φ := funext fun x => by
    refine congrArg (M.map f) (congrArg φ (funext fun i => ?_))
    exact ((s i).naturality f x).symm

/-- The identity. -/
def SimplicialModule.Hom.id (V : SimplicialModule F) : SimplicialModule.Hom V V where
  app _ := LinearMap.id
  naturality _ _ := rfl

/-- The first projection. -/
def SimplicialModule.Hom.fst (V W : SimplicialModule F) : SimplicialModule.Hom (V.prod W) V where
  app m := LinearMap.fst F (V.obj m) (W.obj m)
  naturality _ _ := rfl

/-- The second projection. -/
def SimplicialModule.Hom.snd (V W : SimplicialModule F) : SimplicialModule.Hom (V.prod W) W where
  app m := LinearMap.snd F (V.obj m) (W.obj m)
  naturality _ _ := rfl

/-- **The restriction to the diagonal** of the multilinear operations. -/
def diag (V : SimplicialModule F) (M : CosimplicialModule F) (ι : Type) :
    CosimplicialModule.Hom (multi V M ι) (functions V M) :=
  evaluate M fun _ => SimplicialModule.Hom.id V

theorem diag_apply {m : ℕ} (φ : (multi V M ι).obj m) (x : V.obj m) :
    (diag V M ι).app m φ x = φ fun _ => x :=
  rfl

theorem diag_rename (e : ι ≃ κ) {m : ℕ} (φ : (multi V M ι).obj m) :
    (diag V M κ).app m ((rename V M e).app m φ) = (diag V M ι).app m φ :=
  rfl

/-- **The pullback of multilinear operations** along a natural map. -/
def pull {V W : SimplicialModule F} (s : SimplicialModule.Hom W V) (M : CosimplicialModule F)
    (ι : Type) : CosimplicialModule.Hom (multi V M ι) (multi W M ι) where
  app m :=
    { toFun := fun φ => φ.compLinearMap fun _ => s.app m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality f φ := MultilinearMap.ext fun x => by
    refine congrArg (M.map f) (congrArg φ (funext fun i => ?_))
    exact (s.naturality f (x i)).symm

/-- **The pullback of functions** along a natural map. -/
def pullFunctions {V W : SimplicialModule F} (s : SimplicialModule.Hom W V)
    (M : CosimplicialModule F) : CosimplicialModule.Hom (functions V M) (functions W M) where
  app m :=
    { toFun := fun Θ x => Θ (s.app m x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality f Θ := funext fun x =>
    congrArg (M.map f) (congrArg Θ (s.naturality f x).symm)

theorem diag_pull {V W : SimplicialModule F} (s : SimplicialModule.Hom W V) {m : ℕ}
    (φ : (multi V M ι).obj m) :
    (diag W M ι).app m ((pull s M ι).app m φ) = (pullFunctions s M).app m ((diag V M ι).app m φ) :=
  rfl

end TopComb.ReducedPower
