module

public import TopComb.Index.Height
public import TopComb.Index.Conn
public import TopComb.Index.DoubleCover
public import TopComb.Cohomology.Projective.Detection
public import TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction

@[expose] public section

/-!
# Relations between the ℤ/2-invariants

For free ℤ/2-spaces, in the predicate forms of `Index/Invariants.lean`, `Index/Height.lean` and
`Index/Conn.lean`, with the numerical forms beside them:

* **Borsuk–Ulam** (`coind ≤ ind`, `ind S^d = coind S^d = ht S^d = d`):
  `Z2.CoindexGE.le_of_indexLE`, `Z2.coind_le_ind`, `Z2.ind_sphere`, `Z2.coind_sphere`,
  `Z2.ht_sphere`.
* **`coind ≤ ht`**: `Z2.CoindexGE.heightGE`, `Z2.coind_le_ht` (from
  `Geometry.cover_power_of_coindex`).
* **`ht ≤ ind`**: `Z2.IndexLE.heightLE` (`Index/Height.lean`), `Z2.HeightGE.le_of_indexLE`,
  `Z2.ht_le_ind`.
* **`conn ≥ d - 1` gives `coind ≥ d`**: `ConnGE.coindexGE`, `ConnGE.heightGE`
  (from `ConnectedCover.coindex`).
* **Monotonicity under equivariant maps** `X → Y` (PaperLib's `EquivariantMap ℤˣ X Y`):
  `Z2.IndexLE.pullback`, `Z2.CoindexGE.map`, `Z2.HeightGE.map`, `Z2.HeightLE.pullback`,
  `Z2.ind_le_of_equivariantMap`, `Z2.coind_le_of_equivariantMap`, `Z2.ht_le_of_equivariantMap`;
  the connectivity is a homotopy invariant (`connGE_congr`, `conn_congr`, `Index/Conn.lean`).
* **Dimension**: the index, hence the height, is at most the dimension of a finite CW model of
  the orbit space (`Z2.indexLE_of_cwModel`, `Z2.heightLE_of_cwModel`).
* **Invariant subspaces** (`SubMulAction ℤˣ X`): `Z2.ind_subMulAction_le`,
  `Z2.coind_subMulAction_le`, `Z2.ht_subMulAction_le`.
* **Products with the diagonal action**: `ind (X × Y) ≤ min (ind X) (ind Y)` and
  `min (coind X) (coind Y) ≤ coind (X × Y)` (`Z2.ind_prod_le`, `Z2.min_coind_le_coind_prod`).

The chain `1 + conn X ≤ coind X ≤ ht X ≤ ind X` is the one of §4.3 of arXiv:2307.00299
(H. R. Daneshpajouh, F. Meunier, *Box complexes: at the crossroad of graph theory and topology*).
-/

noncomputable section
open Set Topology
namespace TopComb.Z2

open Examples Height Height.DoubleCover

/-! ### Borsuk–Ulam -/

section BorsukUlam

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- **Borsuk–Ulam: `coind X ≤ ind X`.** -/
theorem CoindexGE.le_of_indexLE {m n : ℕ} (h₁ : CoindexGE X m) (h₂ : IndexLE X n) : m ≤ n :=
  TopComb.CoindexGE.le_of_indexLE h₁ h₂

theorem coind_le_ind [ContinuousConstSMul ℤˣ X] : coind X ≤ ind X :=
  le_of_forall_natCast_le fun n hn => natCast_le_ind_iff.mpr
    ⟨(le_coind_iff.mp hn).nonempty, fun k hk hi => by
      have := (le_coind_iff.mp hn).le_of_indexLE hi
      omega⟩

theorem sphere_neg_one_smul_eq (d : ℕ) : (fun x : Sphere d => (-1 : ℤˣ) • x) = antipode d :=
  funext fun x => TauCeti.Sphere.neg_one_smul x

theorem indexLE_sphere_iff {d k : ℕ} : IndexLE (Sphere d) k ↔ TopComb.IndexLE (antipode d) k := by
  rw [IndexLE, sphere_neg_one_smul_eq]

theorem coindexGE_sphere_iff {d k : ℕ} :
    CoindexGE (Sphere d) k ↔ TopComb.CoindexGE (antipode d) k := by
  rw [CoindexGE, sphere_neg_one_smul_eq]

theorem indexLE_sphere (d : ℕ) : IndexLE (Sphere d) d :=
  indexLE_sphere_iff.mpr (sphere_via_quotient d)

theorem coindexGE_sphere (d : ℕ) : CoindexGE (Sphere d) d :=
  ⟨ContinuousMap.id _, fun x => (TauCeti.Sphere.neg_one_smul x).symm⟩

/-- **Borsuk–Ulam**: there is no equivariant map `S^d → S^k` for `k < d`. -/
theorem le_of_indexLE_sphere {d k : ℕ} (h : IndexLE (Sphere d) k) : d ≤ k :=
  (coindexGE_sphere d).le_of_indexLE h

theorem ind_sphere (d : ℕ) : ind (Sphere d) = d :=
  le_antisymm (ind_le_iff.mpr (indexLE_sphere d)) (natCast_le_ind_iff.mpr
    ⟨sphere_nonempty d, fun k hk h => by have := le_of_indexLE_sphere h; omega⟩)

theorem coind_sphere (d : ℕ) : coind (Sphere d) = d :=
  le_antisymm (coind_le_ind.trans (ind_sphere d).le) (le_coind_iff.mpr (coindexGE_sphere d))

end BorsukUlam

/-! ### `coind ≤ ht ≤ ind` -/

section Height

variable {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]

/-- **`coind ≤ ht`** for a ℤ/2-space with a principal cover `q`: an equivariant map from `S^d`
gives `w₁^d ≠ 0` (`Geometry.cover_power_of_coindex`). -/
theorem CoindexGE.heightGE_of_cover {B : Type} [TopologicalSpace B] {q : C(X, B)}
    (hq : IsQuotientCoveringMap q ℤˣ) {d : ℕ} (h : CoindexGE X d) : HeightGE X d :=
  (heightGE_iff_of_cover hq).mpr ⟨h.nonempty, fun _ hj => Geometry.cover_power_of_coindex hq h hj⟩

/-- **Index bounds height from above**: `ht X ≥ m` and `ind X ≤ n` give `m ≤ n`. -/
theorem HeightGE.le_of_indexLE {m n : ℕ} (h₁ : HeightGE X m) (h₂ : IndexLE X n) : m ≤ n :=
  h₁.le_of_heightLE h₂.heightLE

variable [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]

/-- **`coind ≤ ht`.** -/
theorem CoindexGE.heightGE {d : ℕ} (h : CoindexGE X d) : HeightGE X d :=
  h.heightGE_of_cover isQuotientCoveringMap_orbitMap

theorem coind_le_ht : coind X ≤ ht X :=
  le_of_forall_natCast_le fun _ hn => le_ht_iff.mpr (le_coind_iff.mp hn).heightGE

theorem ht_le_ind : ht X ≤ ind X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [ht_eq_bot_iff.mpr hX]
    exact bot_le
  · exact le_of_forall_le_natCast (fun h => not_isEmpty_iff.mpr hX (ind_eq_bot_iff.mp h))
      fun _ hn => ht_le_iff.mpr (ind_le_iff.mp hn).heightLE

end Height

theorem ht_sphere (d : ℕ) : ht (Sphere d) = d :=
  le_antisymm (ht_le_ind.trans (ind_sphere d).le) ((coind_sphere d).symm.le.trans coind_le_ht)

/-! ### Connectivity gives coindex -/

section Conn

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]

/-- **`conn X ≥ d - 1` gives `coind X ≥ d`** for every ℤ/2-space: extend an equivariant map from
`S^{k-1}` over the upper hemisphere of `S^k`, one dimension at a time
(`ConnectedCover.coindex`). -/
theorem _root_.TopComb.ConnGE.coindexGE {d : ℕ} (h : ConnGE X ((d : ℤ) - 1)) : CoindexGE X d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := h.nonempty (by omega)
    exact coindexGE_zero
  · exact ConnectedCover.coindex (τ := negOne) involutive_neg_one_smul (h.connectedBelow hd)

theorem natCast_le_coind_of_le_conn {d : ℕ} (h : (((d : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ conn X) :
    (d : WithBot ℕ∞) ≤ coind X :=
  le_coind_iff.mpr (le_conn_iff.mp h).coindexGE

omit [ContinuousConstSMul ℤˣ X] in
theorem _root_.TopComb.ConnGE.heightGE {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X]
    [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] {d : ℕ} (h : ConnGE X ((d : ℤ) - 1)) :
    HeightGE X d :=
  h.coindexGE.heightGE

end Conn

/-! ### Equivariant maps -/

section Maps

variable {X Y : Type*} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Y]
  [MulAction ℤˣ Y]

/-- `ind X ≤ ind Y` along an equivariant map `X → Y`. -/
theorem IndexLE.pullback {d : ℕ} (h : IndexLE Y d) (f : EquivariantMap ℤˣ X Y) : IndexLE X d :=
  TopComb.IndexLE.pullback h f.toContinuousMap fun x => f.map_smul' (-1) x

/-- `coind X ≤ coind Y` along an equivariant map `X → Y`. -/
theorem CoindexGE.map {d : ℕ} (h : CoindexGE X d) (f : EquivariantMap ℤˣ X Y) : CoindexGE Y d := by
  obtain ⟨g, hg⟩ := h
  refine ⟨f.toContinuousMap.comp g, fun x => ?_⟩
  change f.toContinuousMap (g (-x)) = (-1 : ℤˣ) • f.toContinuousMap (g x)
  rw [hg, f.map_smul']

theorem ind_le_of_equivariantMap (f : EquivariantMap ℤˣ X Y) : ind X ≤ ind Y := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [ind_eq_bot_iff.mpr hX]
    exact bot_le
  · obtain ⟨x⟩ := hX
    exact le_of_forall_le_natCast (fun h => (ind_eq_bot_iff.mp h).false (f x))
      fun _ hn => ind_le_iff.mpr ((ind_le_iff.mp hn).pullback f)

theorem coind_le_of_equivariantMap [ContinuousConstSMul ℤˣ X] [ContinuousConstSMul ℤˣ Y]
    (f : EquivariantMap ℤˣ X Y) : coind X ≤ coind Y :=
  le_of_forall_natCast_le fun _ hn => le_coind_iff.mpr ((le_coind_iff.mp hn).map f)

end Maps

section HeightMaps

variable {X Y : Type} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Y]
  [MulAction ℤˣ Y]

/-- An equivariant map `X → Y` induces a map of orbit spaces that pulls back `w₁`, so a power of
`w₁(Y)` that vanishes gives a vanishing power of `w₁(X)`. -/
theorem power_w₁_eq_zero_of_map (f : EquivariantMap ℤˣ X Y)
    (hX : IsQuotientCoveringMap (orbitMap X) ℤˣ) (hY : IsQuotientCoveringMap (orbitMap Y) ℤˣ)
    {j : ℕ} (h : power (w₁ hY) j = 0) : power (w₁ hX) j = 0 := by
  have hf : Function.FactorsThrough ((orbitMap Y).comp f.toContinuousMap) (orbitMap X) := by
    intro a b hab
    obtain ⟨g, rfl⟩ := hX.apply_eq_iff_mem_orbit.mp hab
    change orbitMap Y (f.toContinuousMap (g • b)) = orbitMap Y (f.toContinuousMap b)
    rw [f.map_smul', orbitMap_smul]
  let g := hX.toIsQuotientMap.lift _ hf
  have comm (e : X) : orbitMap Y (f.toContinuousMap e) = g (orbitMap X e) :=
    (DFunLike.congr_fun (hX.toIsQuotientMap.lift_comp _ hf) e).symm
  have pull := w₁_natural hX hY f.toContinuousMap g comm (fun e => f.map_smul' (-1) e)
  change Postnikov.pull g Height.R 1 (w₁ hY) = w₁ hX at pull
  rw [← pull, ← Geometry.height_map, h, map_zero]

variable [T2Space Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y]

/-- `ht X ≤ ht Y` along an equivariant map `X → Y`. -/
theorem HeightGE.map {d : ℕ} (h : HeightGE X d) (f : EquivariantMap ℤˣ X Y) : HeightGE Y d := by
  obtain ⟨hX, hn, hp⟩ := h
  exact ⟨isQuotientCoveringMap_orbitMap, hn.map f,
    fun j hj hz => hp j hj (power_w₁_eq_zero_of_map f hX _ hz)⟩

theorem HeightLE.pullback {d : ℕ} (h : HeightLE Y d) (f : EquivariantMap ℤˣ X Y) :
    HeightLE X d := fun hX => power_w₁_eq_zero_of_map f hX isQuotientCoveringMap_orbitMap (h _)

theorem ht_le_of_equivariantMap [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]
    (f : EquivariantMap ℤˣ X Y) : ht X ≤ ht Y :=
  le_of_forall_natCast_le fun _ hn => le_ht_iff.mpr ((le_ht_iff.mp hn).map f)

end HeightMaps

/-! ### Dimension of the orbit space -/

section Dimension

variable {X : Type*} [MetricSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X]

/-- A principal `ℤˣ`-cover of a metric ℤ/2-space is a double cover with deck involution the action
of `-1`. -/
theorem isDoubleCover_of_cover {B : Type*} [TopologicalSpace B] {q : C(X, B)}
    (hq : IsQuotientCoveringMap q ℤˣ) : IsDoubleCover q negOne where
  covering := hq.isCoveringMap
  onto := hq.surjective
  deck _ := hq.map_smul _
  involutive := involutive_neg_one_smul
  free := neg_one_smul_ne
  fiber x y h := by
    obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.mp h
    exact smul_eq_or g x

/-- **The index is at most the dimension of the orbit space**: if the base of a principal
`ℤˣ`-cover of `X` is homotopy equivalent to a finite CW complex with no cells above dimension `d`,
then `ind X ≤ d` (`IsDoubleCover.indexLE_of_cwModel`). -/
theorem indexLE_of_cwModel {B W : Type*} [TopologicalSpace B] [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] [RelCWComplex.Finite (univ : Set W)] {q : C(X, B)}
    (hq : IsQuotientCoveringMap q ℤˣ) {d : ℕ}
    (hd : ∀ n, d < n → IsEmpty (RelCWComplex.cell (univ : Set W) n))
    (e : ContinuousMap.HomotopyEquiv W B) : IndexLE X d :=
  (isDoubleCover_of_cover hq).indexLE_of_cwModel hd e

theorem ind_le_of_cwModel {B W : Type*} [TopologicalSpace B] [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] [RelCWComplex.Finite (univ : Set W)] {q : C(X, B)}
    (hq : IsQuotientCoveringMap q ℤˣ) {d : ℕ}
    (hd : ∀ n, d < n → IsEmpty (RelCWComplex.cell (univ : Set W) n))
    (e : ContinuousMap.HomotopyEquiv W B) : ind X ≤ d :=
  ind_le_iff.mpr (indexLE_of_cwModel hq hd e)

/-- The height is at most the dimension of a finite CW model of the orbit space. -/
theorem heightLE_of_cwModel {X : Type} [MetricSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
    [IsCancelSMul ℤˣ X] {B W : Type*} [TopologicalSpace B] [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] [RelCWComplex.Finite (univ : Set W)] {q : C(X, B)}
    (hq : IsQuotientCoveringMap q ℤˣ) {d : ℕ}
    (hd : ∀ n, d < n → IsEmpty (RelCWComplex.cell (univ : Set W) n))
    (e : ContinuousMap.HomotopyEquiv W B) : HeightLE X d :=
  (indexLE_of_cwModel hq hd e).heightLE

end Dimension

/-! ### Invariant subspaces -/

section Subspace

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- The inclusion of an invariant subspace. -/
def subtypeMap (A : SubMulAction ℤˣ X) : EquivariantMap ℤˣ A X :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl⟩

theorem IndexLE.subMulAction {d : ℕ} (h : IndexLE X d) (A : SubMulAction ℤˣ X) : IndexLE A d :=
  h.pullback (subtypeMap A)

theorem CoindexGE.of_subMulAction {A : SubMulAction ℤˣ X} {d : ℕ} (h : CoindexGE A d) :
    CoindexGE X d :=
  h.map (subtypeMap A)

theorem ind_subMulAction_le (A : SubMulAction ℤˣ X) : ind A ≤ ind X :=
  ind_le_of_equivariantMap (subtypeMap A)

theorem coind_subMulAction_le [ContinuousConstSMul ℤˣ X] (A : SubMulAction ℤˣ X) :
    coind A ≤ coind X :=
  coind_le_of_equivariantMap (subtypeMap A)

theorem HeightGE.of_subMulAction {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X]
    [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] {A : SubMulAction ℤˣ X} {d : ℕ}
    (h : HeightGE A d) : HeightGE X d :=
  h.map (subtypeMap A)

theorem ht_subMulAction_le {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X]
    [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] (A : SubMulAction ℤˣ X) : ht A ≤ ht X :=
  ht_le_of_equivariantMap (subtypeMap A)

end Subspace

/-! ### Products with the diagonal action -/

section Product

variable {X Y : Type*} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Y]
  [MulAction ℤˣ Y]

/-- The first projection of a product with the diagonal action. -/
def fstMap : EquivariantMap ℤˣ (X × Y) X := ⟨ContinuousMap.fst, fun _ _ => rfl⟩

/-- The second projection of a product with the diagonal action. -/
def sndMap : EquivariantMap ℤˣ (X × Y) Y := ⟨ContinuousMap.snd, fun _ _ => rfl⟩

theorem IndexLE.prod_left {d : ℕ} (h : IndexLE X d) : IndexLE (X × Y) d := h.pullback fstMap

theorem IndexLE.prod_right {d : ℕ} (h : IndexLE Y d) : IndexLE (X × Y) d := h.pullback sndMap

theorem CoindexGE.prod {d : ℕ} (hX : CoindexGE X d) (hY : CoindexGE Y d) :
    CoindexGE (X × Y) d := by
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  exact ⟨f.prodMk g, fun x => Prod.ext (hf x) (hg x)⟩

/-- `coind (X × Y) ≥ min (coind X) (coind Y)`: restrict to the smaller sphere and take both maps. -/
theorem CoindexGE.prod_min {m n : ℕ} (hX : CoindexGE X m) (hY : CoindexGE Y n) :
    CoindexGE (X × Y) (min m n) :=
  (hX.mono (min_le_left m n)).prod (hY.mono (min_le_right m n))

theorem ind_prod_le : ind (X × Y) ≤ min (ind X) (ind Y) :=
  le_min (ind_le_of_equivariantMap fstMap) (ind_le_of_equivariantMap sndMap)

theorem min_coind_le_coind_prod [ContinuousConstSMul ℤˣ X] [ContinuousConstSMul ℤˣ Y] :
    min (coind X) (coind Y) ≤ coind (X × Y) :=
  le_of_forall_natCast_le fun _ hn => le_coind_iff.mpr
    ((le_coind_iff.mp (hn.trans (min_le_left _ _))).prod
      (le_coind_iff.mp (hn.trans (min_le_right _ _))))

end Product

end TopComb.Z2
