module

public import TopComb.KTheory.EquivariantProducts.ProductBoundary

/-!
# The periodic sum of the equivariant K-groups

Let `G` be a finite group and `Y` a pointed compact Hausdorff `G`-space. The periodicity
isomorphisms `β : K̃_G^{-n}(Y) ≅ K̃_G^{-n-2}(Y)` identify all groups of even degree with `K̃_G^0(Y)`
and all groups of odd degree with `K̃_G^{-1}(Y)`. This file describes the identifications by
homomorphisms `ι_n : K̃_G^{-n}(Y) → K̃_G^0(Y) ⊕ K̃_G^{-1}(Y)` with `ι_{n+2} β = ι_n`
(`TopComb.periodicIncl`). They are injective, and the image depends only on the parity of `n`.
Hence there are canonical isomorphisms `K̃_G^{-m}(Y) ≅ K̃_G^{-n}(Y)` for `m ≡ n` modulo 2
(`TopComb.bottShift`).

The direct sum has products (`TopComb.periodicMul`) and a homomorphism `Δ` for each closed
embedding (`TopComb.periodicBoundary`), with `ι_{m+n}(x · y) = ι_m(x) · ι_n(y)` and
`ι_n(δ z) = Δ(ι_{n+1} z)`. This makes it possible to compute with products and connecting
homomorphisms in all integral degrees without regard to the representatives.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set

universe u v

namespace TopComb

open BurnsideRing PointedGSpace EquivariantStable EquivariantThom

variable {G : Type u} [Group G]

/-- The reduced group `K̃_G^{-n}(Y) = K̃_G(Sⁿ ∧ Y)` of a pointed `G`-space. -/
abbrev suspensionK (n : ℕ) (Y : PointedGSpace.{v} G) :
    Submodule (repRing ℂ G) (ContinuousK G ((suspension (TrivialRep G n)).obj Y)) :=
  reducedContinuousK ((suspension (TrivialRep G n)).obj Y)

/-- The homomorphism `K̃_G^{-n}(Y') → K̃_G^{-n}(Y)` induced by a pointed map. -/
abbrev suspensionKMap (n : ℕ) {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') :
    suspensionK n Y' →ₗ[repRing ℂ G] suspensionK n Y :=
  reducedKMap ((suspension (TrivialRep G n)).map f)

variable [Finite G]

/-! ### Periodicity and connecting homomorphisms -/

section Boundary

variable (n : ℕ) {A Y Q : PointedGSpace.{v} G} {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A)
  (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
  (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

theorem planeSuspensionK_pointedBott_eq (y : suspensionK n Y) :
    planeSuspensionK n Y (pointedBott n hY y) = bottEquiv (hY.suspension n) y :=
  LinearEquiv.apply_symm_apply _ _

/-- The connecting homomorphisms commute with the periodicity isomorphisms. -/
theorem pointedBoundary_pointedBott (z : suspensionK (n + 1) A) :
    pointedBoundary (n + 2) hA hY hQ hj hc (pointedBott (n + 1) hA z) =
      pointedBott n hQ (pointedBoundary n hA hY hQ hj hc z) := by
  have hA' := hA.suspension n
  have hY' := hY.suspension n
  have hQ' := hQ.suspension n
  have hj' := isClosedEmbedding_suspension n hA hY hj
  have hc' := isCollapse_suspension n hY hQ hc
  have h1 : reducedKMap ((suspension (TrivialRep G 1)).map (planeSuspension n A))
      (lineSuspensionK (n + 2) A (pointedBott (n + 1) hA z)) = reducedKMap (linePlaneExchange _)
        (bottEquiv (hA'.suspension 1) (lineSuspensionK n A z)) := by
    refine (reducedKMap_comp_apply _ (lineSuspension (n + 2) A) _).trans ?_
    rw [lineSuspension_planeSuspension, ← reducedKMap_comp_apply, ← reducedKMap_comp_apply]
    refine congrArg _ ((congrArg _ (planeSuspensionK_pointedBott_eq (n + 1) _ z)).trans ?_)
    exact (bottEquiv_natural (hA'.suspension 1) _ (lineSuspension n A) z).symm
  refine (planeSuspensionK n Q).injective ?_
  rw [planeSuspensionK_pointedBott_eq]
  refine Eq.trans ?_ (cofibreBoundary_bottEquiv hA' hY' hQ' hj' hc' (lineSuspensionK n A z))
  rw [← h1]
  exact (cofibreBoundary_natural _ _ _ _ _ (hA.suspension (n + 2)) (hY.suspension (n + 2))
    (hQ.suspension (n + 2)) (isClosedEmbedding_suspension (n + 2) hA hY hj)
    (isCollapse_suspension (n + 2) hY hQ hc) (planeSuspension n A) (planeSuspension n _)
    (planeSuspension n Q) (planeSuspension_naturality n _).symm
    (planeSuspension_naturality n _).symm _).symm

end Boundary

/-! ### The periodic sum -/

section Incl

variable {Y Y' : PointedGSpace.{v} G} (hY : IsCompactT2 Y) (hY' : IsCompactT2 Y')

/-- The direct sum `K̃_G^0(Y) ⊕ K̃_G^{-1}(Y)`. -/
abbrev PeriodicK (Y : PointedGSpace.{v} G) := suspensionK 0 Y × suspensionK 1 Y

/-- **The homomorphisms** `ι_n : K̃_G^{-n}(Y) → K̃_G^0(Y) ⊕ K̃_G^{-1}(Y)`, given by the periodicity
isomorphisms and the inclusions of the summands. -/
def periodicIncl : ∀ n : ℕ, suspensionK n Y →ₗ[repRing ℂ G] PeriodicK Y
  | 0 => LinearMap.inl _ _ _
  | 1 => LinearMap.inr _ _ _
  | n + 2 => periodicIncl n ∘ₗ (pointedBott n hY).symm.toLinearMap

theorem periodicIncl_zero (y : suspensionK 0 Y) : periodicIncl hY 0 y = (y, 0) := rfl

theorem periodicIncl_one (y : suspensionK 1 Y) : periodicIncl hY 1 y = (0, y) := rfl

theorem periodicIncl_add_two (n : ℕ) (y : suspensionK (n + 2) Y) :
    periodicIncl hY (n + 2) y = periodicIncl hY n ((pointedBott n hY).symm y) := rfl

/-- `ι_{n+2}(β(y)) = ι_n(y)`. -/
theorem periodicIncl_pointedBott (n : ℕ) (y : suspensionK n Y) :
    periodicIncl hY (n + 2) (pointedBott n hY y) = periodicIncl hY n y :=
  congrArg (periodicIncl hY n) ((pointedBott n hY).symm_apply_apply y)

theorem periodicIncl_injective : ∀ n : ℕ, Function.Injective (periodicIncl hY n)
  | 0 => LinearMap.inl_injective
  | 1 => LinearMap.inr_injective
  | n + 2 => (periodicIncl_injective n).comp (pointedBott n hY).symm.injective

theorem range_periodicIncl_add_two (n : ℕ) :
    LinearMap.range (periodicIncl hY (n + 2)) = LinearMap.range (periodicIncl hY n) := by
  rw [periodicIncl, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

theorem range_periodicIncl_mod_two (n : ℕ) :
    LinearMap.range (periodicIncl hY n) = LinearMap.range (periodicIncl hY (n % 2)) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ => rw [range_periodicIncl_add_two, ih, Nat.add_mod_right]

/-- The image of `ι_n` depends only on the parity of `n`. -/
theorem range_periodicIncl_eq {m n : ℕ} (h : m % 2 = n % 2) :
    LinearMap.range (periodicIncl hY m) = LinearMap.range (periodicIncl hY n) := by
  rw [range_periodicIncl_mod_two hY m, range_periodicIncl_mod_two hY n, h]

/-- **The canonical isomorphism** `K̃_G^{-m}(Y) ≅ K̃_G^{-n}(Y)` for `m ≡ n` modulo 2, a composite of
periodicity isomorphisms and their inverses. -/
def bottShift {m n : ℕ} (h : m % 2 = n % 2) : suspensionK m Y ≃ₗ[repRing ℂ G] suspensionK n Y :=
  (LinearEquiv.ofInjective _ (periodicIncl_injective hY m)).trans
    ((LinearEquiv.ofEq _ _ (range_periodicIncl_eq hY h)).trans
      (LinearEquiv.ofInjective _ (periodicIncl_injective hY n)).symm)

/-- The isomorphism `K̃_G^{-m}(Y) ≅ K̃_G^{-n}(Y)` is characterized by `ι_n(y') = ι_m(y)`. -/
theorem periodicIncl_bottShift {m n : ℕ} (h : m % 2 = n % 2) (y : suspensionK m Y) :
    periodicIncl hY n (bottShift hY h y) = periodicIncl hY m y := by
  have h1 := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective _ (periodicIncl_injective hY n))
    (LinearEquiv.ofEq _ _ (range_periodicIncl_eq hY h)
      (LinearEquiv.ofInjective _ (periodicIncl_injective hY m) y))
  exact congrArg Subtype.val h1

theorem bottShift_eq_iff {m n : ℕ} (h : m % 2 = n % 2) (y : suspensionK m Y)
    (z : suspensionK n Y) : bottShift hY h y = z ↔ periodicIncl hY m y = periodicIncl hY n z := by
  rw [← (periodicIncl_injective hY n).eq_iff, periodicIncl_bottShift]

theorem bottShift_self {n : ℕ} (y : suspensionK n Y) : bottShift hY rfl y = y :=
  (bottShift_eq_iff hY rfl y y).2 rfl

theorem bottShift_add_two (n : ℕ) (y : suspensionK n Y) :
    bottShift hY (Nat.add_mod_right n 2).symm y = pointedBott n hY y :=
  (bottShift_eq_iff hY _ y _).2 (periodicIncl_pointedBott hY n y).symm

/-- Every element is the sum of the images of its components. -/
theorem eq_periodicIncl_add (z : PeriodicK Y) :
    z = periodicIncl hY 0 z.1 + periodicIncl hY 1 z.2 := by
  rw [periodicIncl_zero, periodicIncl_one, Prod.mk_add_mk, add_zero, zero_add]

variable {hY} in
/-- Linear maps on the periodic sum agree if they agree on the images of `ι_0` and `ι_1`. -/
theorem periodicK_hom_ext {M : Type*} [AddCommMonoid M] {f f' : PeriodicK Y →+ M}
    (h : ∀ n, n < 2 → ∀ y, f (periodicIncl hY n y) = f' (periodicIncl hY n y)) (z) :
    f z = f' z := by
  rw [eq_periodicIncl_add hY z, map_add, map_add, h 0 two_pos, h 1 one_lt_two]

/-- The homomorphism of the periodic sums induced by a pointed map. -/
def periodicKMap (f : Y ⟶ Y') : PeriodicK Y' →ₗ[repRing ℂ G] PeriodicK Y :=
  LinearMap.prodMap (suspensionKMap 0 f) (suspensionKMap 1 f)

/-- The homomorphisms `ι_n` are natural. -/
theorem periodicKMap_periodicIncl (f : Y ⟶ Y') : ∀ (n : ℕ) (y : suspensionK n Y'),
    periodicKMap f (periodicIncl hY' n y) = periodicIncl hY n (suspensionKMap n f y)
  | 0, y => Prod.ext rfl (map_zero (suspensionKMap 1 f))
  | 1, y => Prod.ext (map_zero (suspensionKMap 0 f)) rfl
  | n + 2, y => by
    obtain ⟨y, rfl⟩ := (pointedBott n hY').surjective y
    rw [periodicIncl_pointedBott, periodicKMap_periodicIncl f n, suspensionKMap,
      ← pointedBott_natural n hY hY', periodicIncl_pointedBott]

omit [Finite G] in
theorem periodicKMap_comp {Y'' : PointedGSpace.{v} G} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (z) :
    periodicKMap (f ≫ g) z = periodicKMap f (periodicKMap g z) := by
  have h (n : ℕ) (y : suspensionK n Y'') :
      suspensionKMap n (f ≫ g) y = suspensionKMap n f (suspensionKMap n g y) := by
    rw [suspensionKMap, Functor.map_comp, reducedKMap_comp_apply]
  exact Prod.ext (h 0 z.1) (h 1 z.2)

end Incl

/-! ### The connecting homomorphism -/

section Delta

variable {A Y Q : PointedGSpace.{v} G} {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A)
  (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
  (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

/-- The connecting homomorphism `Δ` of the periodic sums. On `K̃_G^{-1}(A)` it is the connecting
homomorphism with values in `K̃_G^0(Q)`, on `K̃_G^0(A) ≅ K̃_G^{-2}(A)` the one with values in
`K̃_G^{-1}(Q)`. -/
def periodicBoundary : PeriodicK A →ₗ[repRing ℂ G] PeriodicK Q :=
  LinearMap.prod (pointedBoundary 0 hA hY hQ hj hc ∘ₗ LinearMap.snd _ _ _)
    (pointedBoundary 1 hA hY hQ hj hc ∘ₗ (pointedBott 0 hA).toLinearMap ∘ₗ LinearMap.fst _ _ _)

/-- `Δ(ι_{n+1}(z)) = ι_n(δ z)`. -/
theorem periodicBoundary_periodicIncl : ∀ (n : ℕ) (z : suspensionK (n + 1) A),
    periodicBoundary hA hY hQ hj hc (periodicIncl hA (n + 1) z) =
      periodicIncl hQ n (pointedBoundary n hA hY hQ hj hc z)
  | 0, z => Prod.ext rfl ((congrArg _ (map_zero (pointedBott 0 hA))).trans
      (map_zero (pointedBoundary 1 hA hY hQ hj hc)))
  | 1, z => by
    obtain ⟨z, rfl⟩ := (pointedBott 0 hA).surjective z
    rw [periodicIncl_pointedBott]
    exact Prod.ext (map_zero (pointedBoundary 0 hA hY hQ hj hc)) rfl
  | n + 2, z => by
    obtain ⟨z, rfl⟩ := (pointedBott (n + 1) hA).surjective z
    refine (congrArg _ (periodicIncl_pointedBott hA (n + 1) z)).trans ?_
    rw [periodicBoundary_periodicIncl n z, pointedBoundary_pointedBott, periodicIncl_pointedBott]

/-- `Δ(ι_n(z)) = ι_{n+1}(δ β(z))`. -/
theorem periodicBoundary_periodicIncl_bott (n : ℕ) (z : suspensionK n A) :
    periodicBoundary hA hY hQ hj hc (periodicIncl hA n z) =
      periodicIncl hQ (n + 1) (pointedBoundary (n + 1) hA hY hQ hj hc (pointedBott n hA z)) := by
  rw [← periodicBoundary_periodicIncl, periodicIncl_pointedBott]

end Delta

/-! ### Products -/

section Products

variable {X Y : PointedGSpace.{u} G} (hX : IsCompactT2 X) (hY : IsCompactT2 Y)

/-- **The product of the periodic sums.** -/
def periodicMul : PeriodicK X →ₗ[repRing ℂ G] PeriodicK Y →ₗ[repRing ℂ G]
    PeriodicK (X.smash Y) :=
  let p {m n k : ℕ} (h : m + n = k) (f : PeriodicK X →ₗ[repRing ℂ G] suspensionK m X)
      (g : PeriodicK Y →ₗ[repRing ℂ G] suspensionK n Y) :=
    ((degreeMul h hX hY).compl₁₂ f g).compr₂ (periodicIncl (hX.smash hY) k)
  p (zero_add 0) (LinearMap.fst _ _ _) (LinearMap.fst _ _ _) +
    p (zero_add 1) (LinearMap.fst _ _ _) (LinearMap.snd _ _ _) +
    p (add_zero 1) (LinearMap.snd _ _ _) (LinearMap.fst _ _ _) +
    p one_add_one_eq_two (LinearMap.snd _ _ _) (LinearMap.snd _ _ _)

theorem periodicMul_apply (z : PeriodicK X) (w : PeriodicK Y) : periodicMul hX hY z w =
    periodicIncl (hX.smash hY) 0 (degreeMul (zero_add 0) hX hY z.1 w.1) +
    periodicIncl (hX.smash hY) 1 (degreeMul (zero_add 1) hX hY z.1 w.2) +
    periodicIncl (hX.smash hY) 1 (degreeMul (add_zero 1) hX hY z.2 w.1) +
    periodicIncl (hX.smash hY) 2 (degreeMul one_add_one_eq_two hX hY z.2 w.2) := rfl

theorem degreeMul_zero_left {m n k : ℕ} (h : m + n = k) (y : suspensionK n Y) :
    degreeMul h hX hY 0 y = 0 := by rw [map_zero, LinearMap.zero_apply]

theorem degreeMul_zero_right {m n k : ℕ} (h : m + n = k) (x : suspensionK m X) :
    degreeMul h hX hY x 0 = 0 := map_zero _

theorem periodicMul_zero_zero (x : suspensionK 0 X) (y : suspensionK 0 Y) :
    periodicMul hX hY (x, 0) (y, 0) =
      periodicIncl (hX.smash hY) 0 (degreeMul (zero_add 0) hX hY x y) := by
  rw [periodicMul_apply]
  dsimp only
  rw [degreeMul_zero_left, degreeMul_zero_left, degreeMul_zero_right, map_zero, map_zero, add_zero,
    add_zero, add_zero]

theorem periodicMul_zero_one (x : suspensionK 0 X) (y : suspensionK 1 Y) :
    periodicMul hX hY (x, 0) (0, y) =
      periodicIncl (hX.smash hY) 1 (degreeMul (zero_add 1) hX hY x y) := by
  rw [periodicMul_apply]
  dsimp only
  rw [degreeMul_zero_left, degreeMul_zero_left, degreeMul_zero_right, map_zero, map_zero, map_zero,
    add_zero, add_zero, zero_add]

theorem periodicMul_one_zero (x : suspensionK 1 X) (y : suspensionK 0 Y) :
    periodicMul hX hY (0, x) (y, 0) =
      periodicIncl (hX.smash hY) 1 (degreeMul (add_zero 1) hX hY x y) := by
  rw [periodicMul_apply]
  dsimp only
  rw [degreeMul_zero_left, degreeMul_zero_left, degreeMul_zero_right, map_zero, map_zero, map_zero,
    add_zero, zero_add, zero_add]

theorem periodicMul_one_one (x : suspensionK 1 X) (y : suspensionK 1 Y) :
    periodicMul hX hY (0, x) (0, y) =
      periodicIncl (hX.smash hY) 2 (degreeMul one_add_one_eq_two hX hY x y) := by
  rw [periodicMul_apply]
  dsimp only
  rw [degreeMul_zero_left, degreeMul_zero_left, degreeMul_zero_right, map_zero, map_zero, zero_add,
    zero_add, zero_add]

/-- The homomorphisms `ι_m` and `ι_n` are multiplicative. -/
def IsMulIncl (m n : ℕ) : Prop := ∀ (k : ℕ) (h : m + n = k) (x : suspensionK m X)
  (y : suspensionK n Y), periodicMul hX hY (periodicIncl hX m x) (periodicIncl hY n y) =
    periodicIncl (hX.smash hY) k (degreeMul h hX hY x y)

theorem IsMulIncl.add_two_right {m n : ℕ} (hmn : IsMulIncl hX hY m n) :
    IsMulIncl hX hY m (n + 2) := by
  intro k h x y
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨m + n, by omega⟩
  have hl : m + n = l := by omega
  obtain ⟨y, rfl⟩ := (pointedBott n hY).surjective y
  rw [periodicIncl_pointedBott, hmn l hl, pointedBott_degreeMul_right hl, periodicIncl_pointedBott]

theorem IsMulIncl.add_two_left {m n : ℕ} (hmn : IsMulIncl hX hY m n) :
    IsMulIncl hX hY (m + 2) n := by
  intro k h x y
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨m + n, by omega⟩
  have hl : m + n = l := by omega
  obtain ⟨x, rfl⟩ := (pointedBott m hX).surjective x
  rw [periodicIncl_pointedBott, hmn l hl, pointedBott_degreeMul_left hl, periodicIncl_pointedBott]

theorem isMulIncl : ∀ m n : ℕ, IsMulIncl hX hY m n
  | 0, 0 => by rintro _ rfl x y; exact periodicMul_zero_zero hX hY x y
  | 0, 1 => by rintro _ rfl x y; exact periodicMul_zero_one hX hY x y
  | 1, 0 => by rintro _ rfl x y; exact periodicMul_one_zero hX hY x y
  | 1, 1 => by rintro _ rfl x y; exact periodicMul_one_one hX hY x y
  | m, n + 2 => (isMulIncl m n).add_two_right
  | m + 2, n => (isMulIncl m n).add_two_left

/-- **The homomorphisms `ι_n` are multiplicative**: `ι_m(x) · ι_n(y) = ι_{m+n}(x · y)`. -/
theorem periodicMul_periodicIncl {m n k : ℕ} (h : m + n = k) (x : suspensionK m X)
    (y : suspensionK n Y) : periodicMul hX hY (periodicIncl hX m x) (periodicIncl hY n y) =
      periodicIncl (hX.smash hY) k (degreeMul h hX hY x y) := isMulIncl hX hY m n k h x y

/-- The products of the periodic sums are natural. -/
theorem periodicKMap_periodicMul {X' Y' : PointedGSpace.{u} G} (hX' : IsCompactT2 X')
    (hY' : IsCompactT2 Y') (f : X ⟶ X') (g : Y ⟶ Y') (z : PeriodicK X') (w : PeriodicK Y') :
    periodicKMap (smashHom f g) (periodicMul hX' hY' z w) =
      periodicMul hX hY (periodicKMap f z) (periodicKMap g w) := by
  have key {m n : ℕ} (x : suspensionK m X') (y : suspensionK n Y') :
      periodicKMap (smashHom f g) (periodicMul hX' hY' (periodicIncl hX' m x)
        (periodicIncl hY' n y)) = periodicMul hX hY (periodicKMap f (periodicIncl hX' m x))
          (periodicKMap g (periodicIncl hY' n y)) := by
    rw [periodicMul_periodicIncl hX' hY' rfl, periodicKMap_periodicIncl (hX.smash hY),
      reducedKMap_degreeMul rfl hX hY, periodicKMap_periodicIncl hX, periodicKMap_periodicIncl hY,
      periodicMul_periodicIncl hX hY rfl]
  rw [eq_periodicIncl_add hX' z, eq_periodicIncl_add hY' w]
  simp only [map_add, LinearMap.add_apply, key]

/-- The products of the periodic sums are associative. -/
theorem periodicMul_assoc {Z : PointedGSpace.{u} G} (hZ : IsCompactT2 Z) [LocallyCompactSpace X]
    (x : PeriodicK X) (y : PeriodicK Y) (z : PeriodicK Z) :
    periodicKMap (assocHom X Y Z) (periodicMul (hX.smash hY) hZ (periodicMul hX hY x y) z) =
      periodicMul hX (hY.smash hZ) x (periodicMul hY hZ y z) := by
  have key {m n p : ℕ} (x : suspensionK m X) (y : suspensionK n Y) (z : suspensionK p Z) :
      periodicKMap (assocHom X Y Z) (periodicMul (hX.smash hY) hZ (periodicMul hX hY
        (periodicIncl hX m x) (periodicIncl hY n y)) (periodicIncl hZ p z)) =
      periodicMul hX (hY.smash hZ) (periodicIncl hX m x) (periodicMul hY hZ (periodicIncl hY n y)
        (periodicIncl hZ p z)) := by
    rw [periodicMul_periodicIncl hX hY rfl, periodicMul_periodicIncl hY hZ rfl,
      periodicMul_periodicIncl (hX.smash hY) hZ (add_assoc m n p),
      periodicMul_periodicIncl hX (hY.smash hZ) rfl,
      periodicKMap_periodicIncl (hX.smash (hY.smash hZ)), suspensionKMap,
      degreeMul_assoc hX hY hZ rfl (add_assoc m n p) rfl rfl]
  rw [eq_periodicIncl_add hX x, eq_periodicIncl_add hY y, eq_periodicIncl_add hZ z]
  simp only [map_add, LinearMap.add_apply, key]

/-- The products of the periodic sums are graded commutative. -/
theorem periodicMul_comm {m n : ℕ} (x : suspensionK m X) (y : suspensionK n Y) :
    periodicKMap (swapHom X Y) (periodicMul hY hX (periodicIncl hY n y) (periodicIncl hX m x)) =
      ((-1) ^ (m * n) : ℤ) • periodicMul hX hY (periodicIncl hX m x) (periodicIncl hY n y) := by
  rw [periodicMul_periodicIncl hX hY rfl, periodicMul_periodicIncl hY hX (add_comm n m),
    periodicKMap_periodicIncl (hX.smash hY), suspensionKMap,
    degreeMul_comm rfl (add_comm n m) hX hY, map_zsmul]

variable {A Q : PointedGSpace.{u} G} {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A)
  (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
  (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

/-- `Δ(x · a) = x · Δ(a)`. -/
theorem periodicBoundary_periodicMul_right (x : PeriodicK X) (a : PeriodicK A) :
    periodicBoundary (hX.smash hA) (hX.smash hY) (hX.smash hQ)
        (isClosedEmbedding_smash X hX hA hY hj) (isCollapse_smash X hX hY hQ hc)
        (periodicMul hX hA x a) =
      periodicMul hX hQ x (periodicBoundary hA hY hQ hj hc a) := by
  have key {m n : ℕ} (x : suspensionK m X) (a : suspensionK n A) :
      periodicBoundary (hX.smash hA) (hX.smash hY) (hX.smash hQ)
          (isClosedEmbedding_smash X hX hA hY hj) (isCollapse_smash X hX hY hQ hc)
          (periodicMul hX hA (periodicIncl hX m x) (periodicIncl hA n a)) =
        periodicMul hX hQ (periodicIncl hX m x)
          (periodicBoundary hA hY hQ hj hc (periodicIncl hA n a)) := by
    rw [periodicBoundary_periodicIncl_bott, periodicMul_periodicIncl hX hQ rfl,
      ← pointedBoundary_degreeMul_right rfl hX hA hY hQ hj hc rfl, ← periodicIncl_pointedBott hA n,
      periodicMul_periodicIncl hX hA rfl]
    exact periodicBoundary_periodicIncl _ _ _ _ _ (m + (n + 1)) _
  rw [eq_periodicIncl_add hX x, eq_periodicIncl_add hA a]
  simp only [map_add, LinearMap.add_apply, key]

/-- `Δ(a · x) = (-1)ⁿ Δ(a) · x` for `x` in the image of `ι_n`. -/
theorem periodicBoundary_periodicMul_left {n : ℕ} (a : PeriodicK A) (x : suspensionK n X) :
    periodicBoundary (hA.smash hX) (hY.smash hX) (hQ.smash hX)
        (isClosedEmbedding_smash_right X hX hA hY hj) (isCollapse_smash_right X hX hY hQ hc)
        (periodicMul hA hX a (periodicIncl hX n x)) =
      ((-1) ^ n : ℤ) • periodicMul hQ hX (periodicBoundary hA hY hQ hj hc a)
        (periodicIncl hX n x) := by
  have key {m : ℕ} (a : suspensionK m A) :
      periodicBoundary (hA.smash hX) (hY.smash hX) (hQ.smash hX)
          (isClosedEmbedding_smash_right X hX hA hY hj) (isCollapse_smash_right X hX hY hQ hc)
          (periodicMul hA hX (periodicIncl hA m a) (periodicIncl hX n x)) =
        ((-1) ^ n : ℤ) • periodicMul hQ hX (periodicBoundary hA hY hQ hj hc (periodicIncl hA m a))
          (periodicIncl hX n x) := by
    have h' : m + 1 + 1 + n = m + 1 + n + 1 := by omega
    have h1 := pointedBoundary_degreeMul_left rfl hX hA hY hQ hj hc h' (pointedBott m hA a) x
    rw [periodicBoundary_periodicIncl_bott, periodicMul_periodicIncl hQ hX rfl, ← map_zsmul, ← h1,
      ← periodicIncl_pointedBott hA m, periodicMul_periodicIncl hA hX h']
    exact periodicBoundary_periodicIncl _ _ _ _ _ (m + 1 + n) _
  rw [eq_periodicIncl_add hA a]
  simp only [map_add, LinearMap.add_apply, key, smul_add]

end Products

end TopComb
