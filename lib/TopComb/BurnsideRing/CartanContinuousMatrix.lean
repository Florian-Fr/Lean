module

public import TopComb.BurnsideRing.CartanBundleMaps

/-!
# Continuous matrix families

Use the finite-dimensional space of morphisms between two finite-dimensional
complex spaces. Continuity means that all scalar coordinates are continuous.
This avoids making any choices of norms or bases in the definition.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- Weak continuity, equivalent to coordinate continuity in any finite basis. -/
def MatrixContinuous {V : Type*} [AddCommGroup V] [Module ℂ V] (f : X → V) : Prop :=
  ∀ l : V →ₗ[ℂ] ℂ, Continuous (fun x => l (f x))

namespace MatrixContinuous

variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W] {f g : X → U}

theorem const (u : U) : MatrixContinuous (fun _ : X => u) := fun _ => continuous_const

theorem add (hf : MatrixContinuous f) (hg : MatrixContinuous g) :
    MatrixContinuous (fun x => f x + g x) := by
  intro l
  simp only [map_add]
  exact (hf l).add (hg l)

theorem neg (hf : MatrixContinuous f) : MatrixContinuous (fun x => -f x) := by
  intro l
  simp only [map_neg]
  exact (hf l).neg

theorem linear (hf : MatrixContinuous f) (L : U →ₗ[ℂ] V) :
    MatrixContinuous (fun x => L (f x)) := fun l => hf (l.comp L)

theorem pull {Y : Type*} [TopologicalSpace Y] (hf : MatrixContinuous f)
    {h : Y → X} (hh : Continuous h) : MatrixContinuous (fun y => f (h y)) :=
  fun l => (hf l).comp hh

theorem coordinates {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ U) :
    MatrixContinuous f ↔ ∀ i : ι, Continuous (fun x => b.repr (f x) i) := by
  refine ⟨fun h i => h (b.coord i), fun h l => ?_⟩
  have e : (fun x => l (f x)) = fun x => ∑ i, b.repr (f x) i * l (b i) := by
    funext x
    conv_lhs => rw [← b.sum_repr (f x), map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [e]
  exact continuous_finsetSum _ fun i _ => (h i).mul continuous_const

theorem bilinear [Module.Finite ℂ U] (hf : MatrixContinuous f)
    {h : X → V} (hh : MatrixContinuous h) (L : U → V → W)
    (left : ∀ v, ∃ T : U →ₗ[ℂ] W, ∀ u, T u = L u v)
    (right : ∀ u, ∃ T : V →ₗ[ℂ] W, ∀ v, T v = L u v) :
    MatrixContinuous (fun x => L (f x) (h x)) := by
  intro l
  let b := Module.finBasis ℂ U
  have e : (fun x => l (L (f x) (h x))) =
      fun x => ∑ i, b.repr (f x) i * l (L (b i) (h x)) := by
    funext x
    obtain ⟨T, hT⟩ := left (h x)
    conv_lhs => rw [← hT, ← b.sum_repr (f x), map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    simp only [hT]
  rw [e]
  refine continuous_finsetSum _ fun i _ => ?_
  obtain ⟨T, hT⟩ := right (b i)
  exact ((coordinates b).mp hf i).mul (by simpa only [hT] using (hh.linear T l))

variable {A B C D : FGModuleCat.{0} ℂ}

theorem comp {f : X → (A ⟶ B)} {g : X → (B ⟶ C)}
    (hf : MatrixContinuous f) (hg : MatrixContinuous g) : MatrixContinuous (fun x => f x ≫ g x) :=
  hf.bilinear hg (· ≫ ·) (fun v => ⟨Linear.rightComp ℂ A v, fun _ => rfl⟩)
    (fun u => ⟨Linear.leftComp ℂ C u, fun _ => rfl⟩)

theorem tensor {f : X → (A ⟶ B)} {g : X → (C ⟶ D)}
    (hf : MatrixContinuous f) (hg : MatrixContinuous g) :
    MatrixContinuous (fun x => f x ⊗ₘ g x) := by
  simp only [MonoidalCategory.tensorHom_def]
  exact comp (hf.linear {
    toFun u := u ▷ C
    map_add' := fun _ _ => MonoidalPreadditive.add_whiskerRight _ _
    map_smul' := fun _ _ => MonoidalLinear.smul_whiskerRight _ _ _ })
    (hg.linear {
      toFun v := B ◁ v
      map_add' := fun _ _ => MonoidalPreadditive.whiskerLeft_add _ _
      map_smul' := fun _ _ => MonoidalLinear.whiskerLeft_smul _ _ _ })

end MatrixContinuous

end TopComb.BurnsideRing
