module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.GMapExtension
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.InfiniteWeylGroups
public import TopComb.EquivariantHomotopy.HomotopyRepLie.CoherentOrientations
public import TopComb.EquivariantHomotopy.TorusRepInfinite.UnitDegree

/-!
# Extension of maps and the Whitehead theorem for cell models

Let `G` be a compact Lie group and let `T` be a `G`-space with a cell model with the dimension
function `d`, and `Y` a `G`-space whose fixed sets `Y^H` are homotopy spheres of dimension
`d(H) - 1`.

* `TopComb.HomotopyRep.CellModel.exists_gmap_extension`: a `G`-map to `Y`, defined on the points of
  `T` with orbit type in an upper set, extends to `T`.
* `TopComb.HomotopyRep.CellModel.exists_gmap`: there is a `G`-map `T → Y`.
* `TopComb.HomotopyRep.CellModel.exists_section`: a `G`-map `v : Y → T` has a right inverse up to
  `G`-homotopy if `v^K` has degree one or minus one for the isotropy groups `K` of `T` with finite
  Weyl group.
* `TopComb.HomotopyRep.CellModel.gHomotopyEquivalent_of_isUnit`: a `G`-map between spaces with cell
  models is a `G`-homotopy equivalence if the degrees of `f^K` are one or minus one for all closed
  subgroups `K` with finite `WK`. No condition for the groups with infinite `WK` is needed.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open ContinuousMap (HomotopyEquiv)
open scoped unitInterval

namespace TopComb

open HomotopySphere HomotopyRep ConeCohomology

/-! ### Disk lifting for homotopy spheres -/

section Spheres

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {n : ℕ}

/-- Maps of spheres of dimension less than `n - 1` to a homotopy `(n - 1)`-sphere are
null-homotopic. -/
theorem HomotopySphere.HasIndex.spheresNull (h : HasIndex S n) {q : ℕ} (hq : q < n) :
    SpheresNull S q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hq)
  have : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact absurd (h.zero_iff.mpr hn) (Nat.succ_ne_zero m)
  exact SpheresNull.of_subsingleton_homotopyGroup (m := m)
    (fun k hk y => h.subsingleton_homotopyGroup hk y) (Nat.lt_succ_iff.mp hq)

/-- Every map between homotopy `(n - 1)`-spheres has the disk lifting property in the dimensions
`q` with `q + 1 < n`. -/
theorem HomotopySphere.HasIndex.hasDiskLifting (h : HasIndex S n) (h' : HasIndex S' n)
    (f : C(S, S')) {q : ℕ} (hq : q + 1 < n) : HasDiskLifting f q :=
  HasDiskLifting.of_comp (g := .const S' ()) (h.spheresNull (by omega)).hasDiskLifting
    (h'.spheresNull hq).hasDiskLifting

/-- The projection `S × S' → S` has the disk lifting property in dimension `q` if maps of the
boundary of the `q`-cube to `S'` are null-homotopic. -/
theorem SpheresNull.hasDiskLifting_fst {q : ℕ} (h : SpheresNull S' q) :
    HasDiskLifting (ContinuousMap.fst : C(S × S', S)) q := by
  intro a b hab
  obtain ⟨a₂, ha₂, -⟩ := h.hasDiskLifting (ContinuousMap.snd.comp a) (.const _ ()) fun _ => rfl
  exact ⟨b.prodMk a₂, fun x => Prod.ext (hab x) (ha₂ x), b.comp .snd, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩

/-- The diagonal of a homotopy `(n - 1)`-sphere has the disk lifting property in the dimensions
`q` with `q + 1 < n`. -/
theorem HomotopySphere.HasIndex.hasDiskLifting_diag (h : HasIndex S n) {q : ℕ} (hq : q + 1 < n) :
    HasDiskLifting ((ContinuousMap.id S).prodMk (.id S)) q :=
  HasDiskLifting.of_comp (g := ContinuousMap.fst)
    ((ContinuousMap.HomotopyEquiv.refl S).isWeakHomotopyEquivalence.isNConnected q
      |>.hasDiskLifting le_rfl) (h.spheresNull hq).hasDiskLifting_fst

/-- Maps of degree one or minus one between homotopy spheres have the disk lifting property in all
dimensions. -/
theorem HomotopySphere.HasIndex.hasDiskLifting_of_isUnit {m : ℕ} (h : HasIndex S (m + 1))
    (h' : HasIndex S' (m + 1)) (a : ConeOrientation S (m + 1)) (b : ConeOrientation S' (m + 1))
    (f : C(S, S')) (hf : IsUnit (coneDegree a b f)) (q : ℕ) : HasDiskLifting f q := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_isUnit h h' a b f hf
  let e' : HomotopyEquiv S S' := ⟨f, e.invFun, ((ContinuousMap.Homotopic.refl e.invFun).comp
    he).trans e.left_inv, (he.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv⟩
  exact (e'.isWeakHomotopyEquivalence.isNConnected q).hasDiskLifting le_rfl

end Spheres

namespace HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

/-! ### Disk lifting for fixed sets -/

section Fixed

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  {d : Subgroup G → ℕ}

omit [CompactSpace G] in
/-- If the degree of `f^H` is one or minus one, the map `f^H` has the disk lifting property. -/
theorem hasDiskLifting_of_isUnit_degreeFunction (hX : SphericalSpace X d) (hY : SphericalSpace Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap G X Y) {H : Subgroup G}
    (hf : IsUnit (degreeFunction oX oY f H)) (q : ℕ) :
    HasDiskLifting (fixedSetMap f.1 f.2 H) q := by
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h | h
  · have h1 := (hX.spheres H).zero_iff.mp h
    have h2 := (hY.spheres H).zero_iff.mp h
    intro a b _
    exact (h2.false (b (CubeDisk.center q))).elim
  · rw [degreeFunction_eq _ _ _ h] at hf
    exact HasIndex.hasDiskLifting_of_isUnit (h ▸ hX.spheres H) (h ▸ hY.spheres H) _ _ _ hf q

end Fixed

namespace CellModel

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T Y : Type} [TopologicalSpace T]
  [MulAction G T] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ} (M : CellModel G T d)

include hG M

/-- **Extension of `G`-maps** (tom Dieck, II (3.15) for homotopy representations): a `G`-map to `Y`
on the set of the points of `T` with orbit type in an upper set `Φ` extends to `T`. -/
theorem exists_gmap_extension (hY : SphericalSpace Y d) {Φ : Set (OrbitType G)}
    (hΦ : IsUpperSet Φ) (κ : T → Y) (hκ : ContinuousOn κ {x | orbitTypeOf G x ∈ Φ})
    (hκG : ∀ (g : G), ∀ x ∈ {x : T | orbitTypeOf G x ∈ Φ}, κ (g • x) = g • κ x) :
    ∃ f : GMap G T Y, ∀ x, orbitTypeOf G x ∈ Φ → f.1 x = κ x := by
  have := hY.continuous
  obtain ⟨-, L, -, -, -, h1, h2, h3, -⟩ := M.hasExtensionLifting hG hΦ (Z := PUnit)
    (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) (fun x _ q hq _ => by
      intro a b _
      obtain ⟨a', ha', -⟩ := ((hY.spheres _).spheresNull hq).hasDiskLifting a (.const _ ())
        fun _ => rfl
      exact ⟨a', ha', b.comp .snd, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩)
    (fun _ => PUnit.unit) continuousOn_const (fun _ _ _ _ => rfl) κ hκ hκG fun _ _ => rfl
  exact ⟨⟨⟨L, continuousOn_univ.mp h1⟩, fun g x => h2 g x (mem_univ x)⟩, h3⟩

/-- There is a `G`-map `T → Y`. -/
theorem exists_gmap (hY : SphericalSpace Y d) : Nonempty (GMap G T Y) := by
  by_cases h : Nonempty Y
  · obtain ⟨f, -⟩ := M.exists_gmap_extension hG hY (Φ := ∅) isUpperSet_empty (fun _ => h.some)
      continuousOn_const fun _ _ hx => hx.elim
    exact ⟨f⟩
  · rw [not_nonempty_iff] at h
    have h1 : d ⊥ = 0 := hY.dim_eq_zero_iff.mpr (eq_empty_of_forall_notMem fun x _ => h.false x)
    have h2 := M.spherical.dim_eq_zero_iff.mp h1
    have : IsEmpty T := ⟨fun x => h2.le (show x ∈ fixedPoints (⊥ : Subgroup G) T from fun g => by
      rw [Subsingleton.elim g 1, one_smul])⟩
    exact ⟨⟨⟨isEmptyElim, continuous_of_const fun x => isEmptyElim x⟩, fun _ x => isEmptyElim x⟩⟩

/-- **Right inverses up to homotopy.** Let `v : Y → T` be a `G`-map such that `v^K` has degree one
or minus one for the isotropy groups `K` of `T` with finite `WK`. There is a `G`-map `w : T → Y`
such that `v w` is `G`-homotopic to the identity. -/
theorem exists_section (hY : SphericalSpace Y d) (oY : RepOrientation Y d)
    (oT : RepOrientation T d) (v : GMap G Y T)
    (hv : ∀ x : T, Finite (NormalizerQuotient (stabilizer G x)) →
      IsUnit (degreeFunction oY oT v (stabilizer G x))) :
    ∃ w : GMap G T Y, IsGHomotopic G (v.comp w).1 (GMap.id : GMap G T T).1 := by
  have := hY.continuous
  have hT := M.spherical
  have := hT.continuous
  by_cases h : Nonempty Y
  · obtain ⟨H, L, h1, h2, h3, h4, h5, -, h7⟩ := M.hasExtensionLifting hG (Φ := ∅) isUpperSet_empty
      v.1 v.2 (fun x _ q hq hinf => by
        by_cases hW : Finite (NormalizerQuotient (stabilizer G x))
        · exact hasDiskLifting_of_isUnit_degreeFunction hY hT oY oT v (hv x hW) q
        · exact (hY.spheres _).hasDiskLifting (hT.spheres _) _
            (hinf (not_finite_iff_infinite.mp hW)))
      Prod.snd continuousOn_snd (fun _ _ _ _ => rfl) (fun _ => h.some) continuousOn_const
      (fun _ _ hx => hx.elim) fun _ hx => hx.elim
    let w : GMap G T Y := ⟨⟨L, continuousOn_univ.mp h4⟩, fun g x => h5 g x (mem_univ x)⟩
    rw [univ_prod_univ, continuousOn_univ] at h1
    have h8 : IsGHomotopic G (GMap.id : GMap G T T).1 (v.comp w).1 :=
      ⟨⟨H, h1⟩, fun g t x => h2 g t x (mem_univ x), fun x => h3 _ (.inl ⟨rfl, mem_univ x⟩),
        fun x => (h7 x (mem_univ x)).symm⟩
    exact ⟨w, h8.symm⟩
  · obtain ⟨w⟩ := M.exists_gmap hG hY
    rw [not_nonempty_iff] at h
    have : IsEmpty T := ⟨fun x => h.false (w.1 x)⟩
    refine ⟨w, ?_⟩
    rw [show (v.comp w).1 = (GMap.id : GMap G T T).1 from ContinuousMap.ext fun x => isEmptyElim x]
    exact .refl _

/-- **The equivariant Whitehead theorem in terms of degrees.** Let `T` and `Y` be `G`-spaces with
cell models with the same dimension function. A `G`-map `v : T → Y` is a `G`-homotopy equivalence if
the degree of `v^H` is one or minus one for all closed subgroups `H` with finite `WH`. -/
theorem exists_inverse_of_isUnit (N : CellModel G Y d) (oT : RepOrientation T d)
    (oY : RepOrientation Y d) (v : GMap G T Y)
    (hv : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsUnit (degreeFunction oT oY v H)) :
    ∃ w : GMap G Y T, IsGHomotopic G (w.comp v).1 (GMap.id : GMap G T T).1 ∧
      IsGHomotopic G (v.comp w).1 (GMap.id : GMap G Y Y).1 := by
  have hT := M.spherical
  have hY := N.spherical
  obtain ⟨w, hw⟩ := N.exists_section hG hT oT oY v fun x h => hv _ (hY.isClosed_stabilizer x) h
  obtain ⟨w', hw'⟩ := M.exists_section hG hY oY oT w fun x h => by
    have h1 := degreeFunction_congr oY oY hw (stabilizer G x)
    rw [degreeFunction_comp oY oT oY, degreeFunction_id] at h1
    exact .of_mul_eq_one _ ((mul_comm _ _).trans h1)
  have h1 : IsGHomotopic G v.1 w'.1 :=
    ((hw'.comp_left v).symm.trans (hw.comp_right w'))
  exact ⟨w, (h1.comp_left w).trans hw', hw⟩

/-- Spaces with cell models with the same dimension function are `G`-homotopy equivalent if there is
a `G`-map such that the degrees at the closed subgroups `H` with finite `WH` are one or minus one.
-/
theorem gHomotopyEquivalent_of_isUnit (N : CellModel G Y d) (oT : RepOrientation T d)
    (oY : RepOrientation Y d) (v : GMap G T Y)
    (hv : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsUnit (degreeFunction oT oY v H)) : GHomotopyEquivalent G T Y :=
  let ⟨w, h1, h2⟩ := M.exists_inverse_of_isUnit hG N oT oY v hv
  ⟨v, w, h1, h2⟩

end CellModel

end HomotopyRep

end TopComb
