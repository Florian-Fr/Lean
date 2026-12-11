module

public import Trapezoid.Defs
public import TopComb.Index.Antipodal

@[expose] public section

/-! # Normalizing maps and descending their projective directions -/

noncomputable section

namespace Trapezoid

open TopComb.Examples Topology

/-- The direction of a continuous, nowhere-zero Euclidean map. -/
def normalizedMap {X : Type*} [TopologicalSpace X] {n : ℕ} (F : C(X, E (n+1)))
    (hn : ∀ x, F x ≠ 0) : C(X, Sphere n) where
  toFun x := ⟨NormedSpace.normalize (F x), mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn x))⟩
  continuous_toFun := ((F.continuous.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul F.continuous).subtype_mk _

theorem normalizedMap_neg {X : Type*} [TopologicalSpace X] {n : ℕ} (F : C(X, E (n+1)))
    (hn : ∀ x, F x ≠ 0) {x y : X} (h : F x = -F y) :
    normalizedMap F hn x = -(normalizedMap F hn y) := by
  apply Subtype.ext
  change NormedSpace.normalize (F x) = -NormedSpace.normalize (F y)
  rw [h, NormedSpace.normalize_neg]

/-- Descend a continuous sphere-valued direction that is projectively constant
on the fibers of an open quotient. -/
theorem descendProjective {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {n : ℕ}
    (p : C(X, B)) (hp : IsOpenQuotientMap p) (f : C(X, Sphere n))
    (hf : ∀ x y, p x = p y → projection n (f x) = projection n (f y)) :
    ∃ g : C(B, RP n), ∀ x, projection n (f x) = g (p x) := by
  let q := hp.isQuotientMap
  let F := (projection n).comp f
  have factors : Function.FactorsThrough F p := hf
  exact ⟨q.lift F factors, fun x => (DFunLike.congr_fun (q.lift_comp F factors) x).symm⟩

private theorem projected_congr {m n : ℕ} (g : Sphere m → Sphere n) (odd : ∀ x, g (-x) = -g x)
    {x y : Sphere m} (h : projection m x = projection m y) : projection n (g x) = projection n (g y) := by
  rcases (projectiveDoubleCover m).fiber y x h with rfl | hx
  · rfl
  · change x = -y at hx
    rw [hx, odd]
    exact (projectiveDoubleCover n).deck _

/-- A separately odd map on two spheres induces a map of products of real
projective spaces. The descended map agrees with the direction everywhere. -/
theorem descendOddTwo {m q n : ℕ} (f : C(Sphere m × Sphere q, Sphere n))
    (hl : ∀ x y, f (-x, y) = -f (x, y)) (hr : ∀ x y, f (x, -y) = -f (x, y)) :
    ∃ g : C(RP m × RP q, RP n), ∀ z, projection n (f z) = g (projection m z.1, projection q z.2) := by
  let p := (projection m).prodMap (projection q)
  apply descendProjective p ((TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk m).prodMap
    (TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk q)) f
  rintro ⟨x, y⟩ ⟨u, v⟩ h
  exact (projected_congr (fun t => f (t,y)) (fun t => hl t y) (congrArg Prod.fst h)).trans
    (projected_congr (fun t => f (u,t)) (hr u) (congrArg Prod.snd h))

/-- The descent for three independently odd sphere factors. -/
theorem descendOddThree {m p q n : ℕ} (f : C(Sphere m × Sphere p × Sphere q, Sphere n))
    (h₁ : ∀ x y z, f (-x,y,z) = -f (x,y,z)) (h₂ : ∀ x y z, f (x,-y,z) = -f (x,y,z))
    (h₃ : ∀ x y z, f (x,y,-z) = -f (x,y,z)) :
    ∃ g : C(RP m × RP p × RP q, RP n),
      ∀ z, projection n (f z) = g (projection m z.1, projection p z.2.1, projection q z.2.2) := by
  let cover := (projection m).prodMap ((projection p).prodMap (projection q))
  apply descendProjective cover ((TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk m).prodMap
    ((TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk p).prodMap (TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk q))) f
  rintro ⟨x, y, z⟩ ⟨u, v, w⟩ h
  exact (projected_congr (fun t => f (t,y,z)) (fun t => h₁ t y z) (congrArg Prod.fst h)).trans
    ((projected_congr (fun t => f (u,t,z)) (fun t => h₂ u t z) (congrArg (fun a => a.2.1) h)).trans
      (projected_congr (fun t => f (u,v,t)) (h₃ u v) (congrArg (fun a => a.2.2) h)))

end Trapezoid
