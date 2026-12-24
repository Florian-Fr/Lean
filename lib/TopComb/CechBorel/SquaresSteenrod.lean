module

public import TopComb.CechBorel.SquaresSteenrodTuple
public import TopComb.CechBorel.SquaresCech
public import TopComb.CechBorel.FibreAction

@[expose] public section

/-!
# Steenrod's map in Čech–Borel cohomology

Let `G = {1, T}` have order two, and let `V = (G → ℤ₂)` be the coinduced module. The maps
`CechBorel.tupleSteenrod` for the Borel nerves of the coverings define a map of sets

`CechBorel.steenrodMap : Ȟⁿ_G(A, B; V) → Ȟᴺ_G(A, B; ℤ₂)`,

of interest for `N = 2n`; by Shapiro's lemma its source is `Ȟⁿ(A, B; ℤ₂)`.

* `CechBorel.steenrodMap_toCohomologyIn`: the value on a class of a covering.
* `CechBorel.steenrodMap_naturality`: naturality for equivariant maps.
* `CechBorel.toFibre_steenrodMap`: the restriction to the fibre is the product of the two
  components.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u

section Map

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] (A B : Set X)
  (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)

/-- Steenrod's map for the Borel nerve of a covering. -/
def nerveSteenrod (𝒰 : GCovering G X) (n N : ℕ)
    (x : nerveCohomology 𝒰 A B (twoCoinduced.{u} G) n) :
    nerveCohomology 𝒰 A B (twoCoeff.{u} G) N :=
  tupleSteenrod (K := borelNerve 𝒰 A) (L := borelNerve 𝒰 B) (θ := Prod.snd) (fun _ _ => rfl) hG hT
    n N x

variable {A B} in
/-- Naturality of Steenrod's map for the nerves along a Borel projection. -/
theorem nerveMap_nerveSteenrod {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {A' B' : Set Y}
    {f : X → Y} {𝒱 : GCovering G X} {𝒰 : GCovering G Y} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.id G) f 𝒱 𝒰 p) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (n N : ℕ) (x : nerveCohomology 𝒰 A' B' (twoCoinduced.{u} G) n) :
    (nerveMap hp hA hB (CoeffHom.id (twoCoeff.{u} G)) N).hom
        (nerveSteenrod A' B' hG hT 𝒰 n N x) =
      nerveSteenrod A B hG hT 𝒱 n N
        ((nerveMap hp hA hB (CoeffHom.id (twoCoinduced.{u} G)) n).hom x) :=
  tupleSteenrod_naturality (fun _ _ => rfl) (fun _ _ => rfl) hG hT _ hp.map_borelVertex_smul rfl
    (hp.carries hA) (hp.carries hB) _ _ n N x

variable {A B}

theorem toCohomologyIn_nerveSteenrod_congr (N : ℕ) {n : ℕ} {𝒰 𝒱 : GCovering G X}
    (y : nerveCohomology 𝒰 A B (twoCoinduced.{u} G) n)
    (z : nerveCohomology 𝒱 A B (twoCoinduced.{u} G) n)
    (h : (toCohomologyIn A B (twoCoinduced.{u} G) n 𝒰).hom y =
      (toCohomologyIn A B (twoCoinduced.{u} G) n 𝒱).hom z) :
    (toCohomologyIn A B (twoCoeff.{u} G) N 𝒰).hom (nerveSteenrod A B hG hT 𝒰 n N y) =
      (toCohomologyIn A B (twoCoeff.{u} G) N 𝒱).hom (nerveSteenrod A B hG hT 𝒱 n N z) := by
  have h₁ := inf_refines_left 𝒰 𝒱
  have h₂ := inf_refines_right 𝒰 𝒱
  have hp := isBorelProjection_projection h₁
  have hq := isBorelProjection_projection h₂
  let y' := (nerveMap hp (subset_refl A) (subset_refl B) (CoeffHom.id (twoCoinduced.{u} G)) n).hom y
  let z' := (nerveMap hq (subset_refl A) (subset_refl B) (CoeffHom.id (twoCoinduced.{u} G)) n).hom z
  have hyz : (toCohomologyIn A B (twoCoinduced.{u} G) n (𝒰.inf 𝒱)).hom (y' - z') = 0 :=
    (LinearMap.map_sub _ y' z').trans (sub_eq_zero.2 ((toCohomologyIn_nerveMap h₁ hp n y).trans
      (h.trans (toCohomologyIn_nerveMap h₂ hq n z).symm)))
  obtain ⟨𝒲, h𝒲, h0⟩ := exists_refines_nerveMap_eq_zero _ hyz
  have hr := isBorelProjection_projection h𝒲
  have h0' := sub_eq_zero.1 ((LinearMap.map_sub _ y' z').symm.trans h0)
  have key : ∀ w : nerveCohomology (𝒰.inf 𝒱) A B (twoCoinduced.{u} G) n,
      (toCohomologyIn A B (twoCoeff.{u} G) N _).hom (nerveSteenrod A B hG hT _ n N w) =
        (toCohomologyIn A B (twoCoeff.{u} G) N 𝒲).hom (nerveSteenrod A B hG hT 𝒲 n N
          ((nerveMap hr (subset_refl A) (subset_refl B) (CoeffHom.id _) n).hom w)) := fun w =>
    (toCohomologyIn_nerveMap h𝒲 hr N _).symm.trans
      (congrArg _ (nerveMap_nerveSteenrod hG hT hr _ _ n N w))
  refine (toCohomologyIn_nerveMap h₁ hp N _).symm.trans
    (Eq.trans ?_ (toCohomologyIn_nerveMap h₂ hq N _))
  rw [nerveMap_nerveSteenrod, nerveMap_nerveSteenrod]
  exact (key y').trans ((congrArg (fun w => (toCohomologyIn A B (twoCoeff.{u} G) N 𝒲).hom
    (nerveSteenrod A B hG hT 𝒲 n N w)) h0').trans (key z').symm)

variable (A B) in
/-- **Steenrod's map** `Ȟⁿ_G(A, B; G → ℤ₂) → Ȟᴺ_G(A, B; ℤ₂)`. -/
def steenrodMap (n N : ℕ) (x : cohomologyIn A B (twoCoinduced.{u} G) n) :
    cohomologyIn A B (twoCoeff.{u} G) N :=
  (toCohomologyIn A B (twoCoeff.{u} G) N (exists_toCohomologyIn_eq x).choose).hom
    (nerveSteenrod A B hG hT _ n N (exists_toCohomologyIn_eq x).choose_spec.choose)

/-- Steenrod's map on the class of a covering. -/
theorem steenrodMap_toCohomologyIn (N : ℕ) {n : ℕ} (𝒰 : GCovering G X)
    (y : nerveCohomology 𝒰 A B (twoCoinduced.{u} G) n) :
    steenrodMap A B hG hT n N ((toCohomologyIn A B (twoCoinduced.{u} G) n 𝒰).hom y) =
      (toCohomologyIn A B (twoCoeff.{u} G) N 𝒰).hom (nerveSteenrod A B hG hT 𝒰 n N y) :=
  toCohomologyIn_nerveSteenrod_congr hG hT N _ _
    (exists_toCohomologyIn_eq _).choose_spec.choose_spec

/-- **Naturality of Steenrod's map** for equivariant maps `f : (X; A, B) → (Y; A', B')`. -/
theorem steenrodMap_naturality {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {A' B' : Set Y}
    {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = MonoidHom.id G g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (n N : ℕ)
    (x : cohomologyIn A' B' (twoCoinduced.{u} G) n) :
    (cohomologyInMap (MonoidHom.id G) hf hfe hA hB (CoeffHom.id (twoCoeff.{u} G)) N).hom
        (steenrodMap A' B' hG hT n N x) =
      steenrodMap A B hG hT n N
        ((cohomologyInMap (MonoidHom.id G) hf hfe hA hB (CoeffHom.id (twoCoinduced.{u} G))
          n).hom x) := by
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong hf hfe 𝒰
  have e₁ := fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap hf hfe hp hA hB (CoeffHom.id (twoCoeff.{u} G)) N)) y
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap hf hfe hp hA hB (CoeffHom.id (twoCoinduced.{u} G)) n)) x
  rw [steenrodMap_toCohomologyIn]
  refine (e₁ _).trans (Eq.trans ?_ (congrArg _ e₂).symm)
  refine Eq.trans ?_ (steenrodMap_toCohomologyIn hG hT N _ _).symm
  exact congrArg _ (nerveMap_nerveSteenrod hG hT hp hA hB n N x)

/-- **Steenrod's map on the fibre**: along the inclusion of a trivial group it becomes the product
of the two components. -/
theorem toFibre_steenrodMap {H : Type} [Group H] [MulAction H X]
    (hH : ∀ (h : H) (x : X), id (h • x) = (1 : H →* G) h • id x) {n N : ℕ} (hN : n + n = N)
    (x : cohomologyIn A B (twoCoinduced.{u} G) n) :
    (cohomologyInMap (1 : H →* G) continuous_id hH (subset_refl A) (subset_refl B)
        (CoeffHom.ofTrivial _ LinearMap.id) N).hom (steenrodMap A B hG hT n N x) =
      cup (scalarPairing (twoCoeff.{u} H)) A (Set.subset_union_left (s := B) (t := B)) hN
        ((cohomologyInMap (1 : H →* G) continuous_id hH (subset_refl A) (subset_refl B)
          (evalAt.{u} H 1) n).hom x)
        ((cohomologyInMap (1 : H →* G) continuous_id hH (subset_refl A) (subset_refl B)
          (evalAt.{u} H T) n).hom x) := by
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := (1 : H →* G)) continuous_id hH 𝒰
  have e₁ := fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap continuous_id hH hp (subset_refl A) (subset_refl B)
      (CoeffHom.ofTrivial (M₂ := fieldCoeff.{0, u} (ZMod 2)) _ LinearMap.id) N)) y
  have e₂ := fun h : G => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap continuous_id hH hp (subset_refl A) (subset_refl B)
      (evalAt.{u} H h) n)) x
  rw [steenrodMap_toCohomologyIn]
  refine (e₁ _).trans (Eq.trans ?_ (congrArg₂ (fun a b => cup (scalarPairing (twoCoeff.{u} H)) A
    (Set.subset_union_left (s := B) (t := B)) hN a b) (e₂ 1) (e₂ T)).symm)
  refine Eq.trans ?_ (cup_toCohomologyIn _ _ hN _ _ _).symm
  exact congrArg _ (tupleSteenrod_fibre (fun _ _ => rfl) hG hT _ hp.map_borelVertex_smul
    (fun _ => rfl) (hp.carries (subset_refl A)) (hp.carries (subset_refl B)) _ hN x)

end Map

end TopComb.CechBorel
