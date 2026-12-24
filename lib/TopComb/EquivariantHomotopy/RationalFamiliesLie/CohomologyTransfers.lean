module

public import TopComb.EquivariantHomotopy.RationalFamiliesLie.CohomologyTransformations
public import TopComb.EquivariantHomotopy.RationalFamiliesLie.OrbitTransfers

/-!
# Localization of cohomology with families for theories with transfers

The statement of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(10.3),
for equivariant **cohomology** theories. Let `G` be a compact Lie group, `h` an equivariant
cohomology theory and `h^U(X, A) = h(G/U × (X, A))` for closed subgroups `U` of `G`.

* `GCohomologyTheory.OrbitTransfers h`: the groups `h(X, A)` are `A(G)`-modules, the groups
  `h^U(X, A)` are `A(U)`-modules, and for `K ⊆ U` there are transfers `ind : h^K → h^U`. The
  restriction `r : h^U → h^K` is induced by `G/K → G/U`. The conditions are `r(x y) = s(x) r(y)`
  ((10.1)), and that `ind ∘ r` is multiplication by `[U/K]` ((10.2)).
* `OrbitTransfers.IsRestrictionCompatible`: the element `y ∈ A(G)` acts on
  `h(G/U × (X, A)) = h^U(X, A)` as its restriction `s(y) ∈ A(U)`.
* `OrbitTransfers.exists_separating_eq`, `OrbitTransfers.bijective_localize_act`,
  `OrbitTransfers.bijective_localizedToLocalized`: let `h` be additive, let `q(K, p) = q(H, p)` for
  `K ∈ 𝔉₁ ∖ 𝔉₂`, and let **the groups `h^*[𝔉₁, 𝔉₂](X, A)` have no torsion prime to `p`**. Then
  multiplication by `y ∉ q(H, p)` is an automorphism of `h^*[𝔉₁, 𝔉₂](X, A)_(p)`, and
  `h^*[𝔉₁, 𝔉₂](X, A)_(p) → h^*[𝔉₁, 𝔉₂](X, A)_q` is an isomorphism.

The condition on the torsion is used because the cohomology of the classifying spaces is computed
by infinite products, and localization does not commute with infinite products. The condition holds
if the groups `h^q(X, A)` are modules over `ℤ_(p)`, respectively over `ℚ` for `p = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Function

namespace TopComb

open GTopPair LieBurnsideRing

universe v

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

namespace GCohomologyTheory

/-- **Cohomology theories with transfers** (tom Dieck, *Transformation Groups*, p. 285, for
cohomology). The groups `h^q(X, A)` are modules over `A(G)`, the groups
`h^U(X, A) = h(G/U × (X, A))`, `U ⊆ G` a closed subgroup, are modules over `A(U)`, and there are
transfers `ind : h^K(X, A) → h^U(X, A)` for `K ⊆ U`. All data are natural in `(X, A)`. The
restriction `r : h^U(X, A) → h^K(X, A)` is induced by `G/K → G/U`; the conditions are (10.1) and
(10.2). -/
structure OrbitTransfers (h : GCohomologyTheory.{0, v} G) where
  /-- The action of `A(G)` on `h^q(X, A)`. -/
  act : ∀ q P, LieBurnsideRing G →+* AddMonoid.End ((h.h q).obj (op P))
  map_act : ∀ q {P Q : GTopPair G} (f : P ⟶ Q) y x, h.map q f (act q Q y x) =
    act q P y (h.map q f x)
  d_act : ∀ q P y x, h.d q P (act q (ofSpace P.sub) y x) = act (q + 1) P y (h.d q P x)
  /-- The action of `A(U)` on `h^U(X, A) = h(G/U × (X, A))`. -/
  orbitAct : ∀ (U : SubgroupSpace G) q P,
    LieBurnsideRing U.toSubgroup →+* AddMonoid.End ((h.h q).obj (op (orbitProd U P)))
  map_orbitAct : ∀ U q {P Q : GTopPair G} (f : P ⟶ Q) y x,
    h.map q (prodMap (𝟙 _) f) (orbitAct U q Q y x) = orbitAct U q P y (h.map q (prodMap (𝟙 _) f) x)
  /-- The transfer `ind : h^K(X, A) → h^U(X, A)`. -/
  ind : ∀ {K U : SubgroupSpace G} (_ : K.toSubgroup ≤ U.toSubgroup) q P,
    (h.h q).obj (op (orbitProd K P)) →+ (h.h q).obj (op (orbitProd U P))
  map_ind : ∀ {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup) q {P Q : GTopPair G}
    (f : P ⟶ Q) x, h.map q (prodMap (𝟙 _) f) (ind hKU q Q x) =
      ind hKU q P (h.map q (prodMap (𝟙 _) f) x)
  /-- Display (10.1). -/
  map_orbitProdMap_orbitAct : ∀ {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup) q P y x,
    h.map q (orbitProdMap hKU P) (orbitAct U q P y x) =
      orbitAct K q P (resOfLE hKU y) (h.map q (orbitProdMap hKU P) x)
  /-- Display (10.2). -/
  ind_map_orbitProdMap : ∀ {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup) q P x,
    ind hKU q P (h.map q (orbitProdMap hKU P) x) = orbitAct U q P (orbitIn K U) x

namespace OrbitTransfers

variable {h : GCohomologyTheory.{0, v} G} (T : h.OrbitTransfers)

/-- The element `y ∈ A(G)` acts on `h(G/U × (X, A)) = h^U(X, A)` as its restriction
`s(y) ∈ A(U)`, for all closed subgroups `U`. -/
def IsRestrictionCompatible : Prop :=
  ∀ (U : SubgroupSpace G) q P y x, T.act q (orbitProd U P) y x =
    T.orbitAct U q P (resSubgroup U y) x

/-- **Multiplication by `y ∈ A(G)`** as an endomorphism of the cohomology theory `h`. -/
def smulHom (y : LieBurnsideRing G) : Hom h h where
  app q :=
    { app := fun P => AddCommGrpCat.ofHom (T.act q P.unop y)
      naturality := fun P Q f => by
        ext x
        exact (T.map_act q f.unop y x).symm }
  comm q P x := (T.d_act q P y x).symm

/-- The transformation `smulHom y` is the action of `y`. -/
theorem smulHom_app (y : LieBurnsideRing G) (q : ℤ) (P : GTopPair G) (x : (h.h q).obj (op P)) :
    ((T.smulHom y).app q).app (op P) x = T.act q P y x := rfl

/-- The integer `n ∈ A(G)` acts as multiplication by `n`. -/
theorem act_intCast (q : ℤ) (P : GTopPair G) (n : ℤ) (x : (h.h q).obj (op P)) :
    T.act q P (n : LieBurnsideRing G) x = n • x := by
  rw [map_intCast]
  rfl

/-- `(y z) x = y (z x)`. -/
theorem act_mul (q : ℤ) (P : GTopPair G) (y z : LieBurnsideRing G) (x : (h.h q).obj (op P)) :
    T.act q P (y * z) x = T.act q P y (T.act q P z x) := by
  rw [map_mul]
  rfl

/-- `(y - z) x = y x - z x`. -/
theorem act_sub (q : ℤ) (P : GTopPair G) (y z : LieBurnsideRing G) (x : (h.h q).obj (op P)) :
    T.act q P (y - z) x = T.act q P y x - T.act q P z x := by
  rw [map_sub]
  rfl

/-- If `z² = n z` in `A(G)`, then `z (z x) = n (z x)`. -/
theorem act_act_of_mul_self {z : LieBurnsideRing G} {n : ℤ} (hz : z * z = n * z) (q : ℤ)
    (P : GTopPair G) (x : (h.h q).obj (op P)) :
    T.act q P z (T.act q P z x) = n • T.act q P z x := by
  rw [← T.act_mul, hz, T.act_mul, T.act_intCast]

/-- **The action on orbits.** Let `z ∈ A(G)` with `z² = n z`, such that multiplication by `n` is
injective on the groups `h^q(G/K × P)`, `K ∈ 𝔉₁`, and let `𝔉₁` be a set of closed subgroups which
contains the closed subgroups of its members, such that for `K ∈ 𝔉₁` either `h^*(G/K × P) = 0` or
`φ_K(z) = 0`. Then `z` acts as zero on `h^*(G/K × P)` for all `K ∈ 𝔉₁`. -/
theorem act_orbitProd_eq_zero (hT : T.IsRestrictionCompatible) {z : LieBurnsideRing G} {n : ℤ}
    (hz : z * z = n * z) {𝔉₁ : Set (Subgroup G)}
    (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁) {P : GTopPair G}
    (hn : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ → ∀ q (x : (h.h q).obj (op (orbitProd K P))),
      n • x = 0 → x = 0)
    (hP : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ →
      (∀ q, Subsingleton ((h.h q).obj (op (orbitProd K P)))) ∨ mark K z = 0)
    (K : SubgroupSpace G) (hK : K.toSubgroup ∈ 𝔉₁) (q : ℤ)
    (x : (h.h q).obj (op (orbitProd K P))) : T.act q (orbitProd K P) z x = 0 := by
  suffices ∀ L : Subgroup G, ∀ K : SubgroupSpace G, K.toSubgroup = L → L ∈ 𝔉₁ →
      ∀ x : (h.h q).obj (op (orbitProd K P)), T.act q (orbitProd K P) z x = 0 from
    this _ K rfl hK x
  intro L
  induction L using (wellFounded_isClosed_lt hG.out).induction with
  | _ L ih =>
    rintro K rfl hK x
    rcases hP K hK with h0 | h0
    · exact (h0 q).elim _ _
    refine hn K hK q _ ((T.act_act_of_mul_self hz q _ x).symm.trans ?_)
    rw [hT K q P z (T.act q (orbitProd K P) z x)]
    have key := mem_closure_orbitIn K ((mark_top_resSubgroup K z).trans h0)
    generalize resSubgroup K z = y at key
    induction key using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨M, hM, rfl⟩ := hy
      rw [← T.ind_map_orbitProdMap hM.le, T.map_act]
      exact (congrArg (T.ind hM.le q P) (ih M.toSubgroup ⟨M.isClosed, hM⟩ M rfl
        (hle _ hK _ hM.le M.isClosed) _)).trans (map_zero _)
    | zero =>
      rw [map_zero]
      rfl
    | add y y' _ _ hy hy' =>
      rw [map_add]
      exact (congrArg₂ (· + ·) hy hy').trans (add_zero _)
    | neg y _ hy =>
      rw [map_neg]
      exact (congrArg Neg.neg hy).trans neg_zero

/-! ### Cohomology with families -/

section Families

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

omit [CompactSpace G] [T2Space G] hG in
/-- `h^q[𝔉₁, 𝔉₂](G/K × X) = 0` for `K ∈ 𝔉₂`. -/
theorem _root_.TopComb.GCohomologyTheory.subsingleton_orbitProd_of_isFamilyPair
    (h : GCohomologyTheory.{0, v} G) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) {K : SubgroupSpace G}
    (hK : K.toSubgroup ∈ 𝔉₂) (Y : Type) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (q : ℤ) : Subsingleton ((h.h q).obj (op (orbitProd K (GTopPair.prodPair E (ofSpace Y))))) :=
  ⟨fun x y => eq_of_forall_injective fun I _ f =>
    have h1 : (f : ((h.dual I).h q).obj (orbitProd K (GTopPair.prodPair E (ofSpace Y)))) = 0 :=
      ((h.dual I).subsingleton_orbitProd_of_isFamilyPair hE hK Y q).elim _ _
    (DFunLike.congr_fun (F := _ →+ I) h1 x).trans (DFunLike.congr_fun (F := _ →+ I) h1 y).symm⟩

variable (hT : T.IsRestrictionCompatible) (hh : h.IsAdditive) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
  (hc : ∀ K ∈ 𝔉₁, IsClosed (K : Set G))
  (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁)
include hT hh hE hc hle

/-- **The action on cohomology with families.** Let `h` be additive and `(E₁, E₂)` a pair of
classifying spaces for `𝔉₁` and `𝔉₂`. Let `z ∈ A(G)` with `z² = n z` and `φ_K(z) = 0` for all
`K ∈ 𝔉₁ ∖ 𝔉₂`, and let multiplication by `n` be injective on the groups `h^q[𝔉₁, 𝔉₂](X, A)`. Then
`z` acts as zero on `h^*[𝔉₁, 𝔉₂](X, A)` for all `(X, A)`. -/
theorem act_prodPair_eq_zero {z : LieBurnsideRing G} {n : ℤ} (hz : z * z = n * z)
    (hn : ∀ q P (x : (h.h q).obj (op (GTopPair.prodPair E P))), n • x = 0 → x = 0)
    (hm : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ \ 𝔉₂ → mark K z = 0) (q : ℤ) (P : GTopPair G)
    (x : (h.h q).obj (op (GTopPair.prodPair E P))) : T.act q (GTopPair.prodPair E P) z x = 0 := by
  classical
  have h1 := T.act_act_of_mul_self hz
  have h2 := isPropOver_of_isFamilyNumerable
    (Hom.isNumerablyLocal_vanishesOn (t := T.smulHom z) hE.halo h1 hn hh)
    (fun K hK Y _ _ _ f => ?_) hE.space.isFamilyNumerable
  · have h3 : (T.smulHom z).VanishesOn E (GTopPair.prodPair (ofSpace E.carrier) P) :=
      Hom.VanishesOn.pair hE.halo h1 hn
        (h2 _ ((⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩ :
          EquivariantMap G (E.carrier × P.carrier) E.carrier).comp (inclMap _)))
        (h2 _ ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩)
    let i : GTopPair.prodPair E P ⟶ GTopPair.prodPair E (GTopPair.prodPair (ofSpace E.carrier) P) :=
      ⟨⟨⟨fun p => (p.1, (p.1, p.2)), by fun_prop⟩, fun _ _ => rfl⟩,
        fun p hp => hp.imp id fun h => Or.inr h⟩
    let r : GTopPair.prodPair E (GTopPair.prodPair (ofSpace E.carrier) P) ⟶ GTopPair.prodPair E P :=
      ⟨⟨⟨fun p => (p.1, p.2.2), by fun_prop⟩, fun _ _ => rfl⟩,
        fun p hp => hp.imp id fun h => h.resolve_left fun h => h⟩
    have h4 := h.map_map_of_gHomotopic q (i := i) (r := r) (.refl _) x
    rw [← h4, ← T.map_act]
    exact (congrArg (h.map q i) (h3 q _)).trans (map_zero _)
  · -- the `G`-spaces over `G/K`
    intro q x
    have h3 := T.act_orbitProd_eq_zero hT hz hle (P := GTopPair.prodPair E (ofSpace Y))
      (fun L _ q x hx => ?_)
      (fun L hL => or_iff_not_imp_left.2 fun h0 => hm L ⟨hL, fun h' =>
        h0 (h.subsingleton_orbitProd_of_isFamilyPair hE h' Y)⟩) (.mk K (hc K hK)) hK q
    · let i : GTopPair.prodPair E (ofSpace Y) ⟶
          orbitProd (.mk K (hc K hK)) (GTopPair.prodPair E (ofSpace Y)) :=
        ⟨⟨⟨fun p => (f p.2, p), by fun_prop⟩, fun g p => Prod.ext (f.map_smul g p.2) rfl⟩,
          fun p hp => Or.inr hp⟩
      let r : orbitProd (.mk K (hc K hK)) (GTopPair.prodPair E (ofSpace Y)) ⟶
          GTopPair.prodPair E (ofSpace Y) :=
        ⟨⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩, fun p hp => hp.resolve_left fun h => h⟩
      have h4 := h.map_map_of_gHomotopic q (i := i) (r := r) (.refl _) x
      change T.act q _ z x = 0
      rw [← h4, ← T.map_act, h3, map_zero]
    · -- `G/L × (E × Y)` is `G`-homeomorphic to `E × (G/L × Y)`
      let a : orbitProd L (GTopPair.prodPair E (ofSpace Y)) ⟶
          GTopPair.prodPair E (ofSpace ((G ⧸ L.toSubgroup) × Y)) :=
        ⟨⟨⟨fun p => (p.2.1, (p.1, p.2.2)), by fun_prop⟩, fun _ _ => rfl⟩, fun p hp =>
          Or.inl ((hp.resolve_left fun h => h).resolve_right fun h => h)⟩
      let b : GTopPair.prodPair E (ofSpace ((G ⧸ L.toSubgroup) × Y)) ⟶
          orbitProd L (GTopPair.prodPair E (ofSpace Y)) :=
        ⟨⟨⟨fun p => (p.2.1, (p.1, p.2.2)), by fun_prop⟩, fun _ _ => rfl⟩, fun p hp =>
          Or.inr (Or.inl (hp.resolve_right fun h => h))⟩
      have h4 := h.map_map_of_gHomotopic q (i := a) (r := b) (.refl _) x
      rw [← h4, hn q _ (h.map q b x) (by rw [← map_zsmul, hx, map_zero]), map_zero]

variable {p : ℕ} (hp : p.Prime ∨ p = 0) {H : SubgroupSpace G}
  (hq : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ \ 𝔉₂ → primeIdeal K p = primeIdeal H p)
  (hD : ∀ q P, ∀ d ∈ notDvdSubmonoid p hp, ∀ x : (h.h q).obj (op (GTopPair.prodPair E P)),
    d • x = 0 → x = 0)
include hq hD

/-- Let `h` be additive, let `q(K, p) = q(H, p)` for `K ∈ 𝔉₁ ∖ 𝔉₂`, and let the groups
`h^*[𝔉₁, 𝔉₂](X, A)` have no torsion prime to `p`. For `y ∉ q(H, p)` there are `w ∈ A(G)` and an
integer `m`, prime to `p`, such that `y w` acts on `h^*[𝔉₁, 𝔉₂](X, A)` as `m`. -/
theorem exists_separating_eq {y : LieBurnsideRing G} (hy : y ∉ primeIdeal H p) :
    ∃ w : LieBurnsideRing G, ∃ m ∈ notDvdSubmonoid p hp,
      ∀ q P (x : (h.h q).obj (op (GTopPair.prodPair E P))), T.act q _ (y * w) x = m • x := by
  obtain ⟨e, w, n, m, hn, hm, h1, -, h2, h3⟩ := exists_separating hp y
  refine ⟨w, m, hm, fun q P x => ?_⟩
  have h4 : (e - n) * (e - n) = ((-n : ℤ) : LieBurnsideRing G) * (e - n) := by
    push_cast
    linear_combination h2
  have h5 := T.act_prodPair_eq_zero hT hh hE hc hle h4
    (fun q P => hD q P _ (neg_mem_notDvdSubmonoid hn)) (fun K hK => by
      have h6 : ¬ (p : ℤ) ∣ mark K y := fun h => hy (hq K hK ▸ mem_primeIdeal.2 h)
      rw [map_sub, h1 K h6, map_intCast, Int.cast_id, sub_self]) q P x
  rw [T.act_sub, T.act_intCast, sub_eq_zero] at h5
  refine sub_eq_zero.1 (hD q P n hn _ ?_)
  rw [smul_sub, sub_eq_zero]
  calc n • T.act q _ (y * w) x = T.act q _ (y * w * e) x := by
        rw [T.act_mul q _ (y * w) e, h5, map_zsmul]
    _ = n • m • x := by rw [h3, T.act_mul, T.act_intCast, h5, smul_comm]

/-- **Proposition IV.(10.3) for cohomology, first part**: if the groups `h^*[𝔉₁, 𝔉₂](X, A)` have no
torsion prime to `p`, then multiplication by `y ∉ q(H, p)` is an automorphism of
`h^*[𝔉₁, 𝔉₂](X, A)_(p)`. -/
theorem bijective_localize_act {y : LieBurnsideRing G} (hy : y ∉ primeIdeal H p) (q : ℤ)
    (P : GTopPair G) : Bijective (localizeHom (notDvdSubmonoid p hp)
      (T.act q (GTopPair.prodPair E P) y)) := by
  obtain ⟨w, m, hm, h1⟩ := T.exists_separating_eq hT hh hE hc hle hp hq hD hy
  refine bijective_localizeHom_of_torsion _ (f := T.act q (GTopPair.prodPair E P) y)
    (w := T.act q (GTopPair.prodPair E P) w) (fun x => ?_) hm fun x => ?_
  · exact (T.act_mul q _ y w x).symm.trans (mul_comm y w ▸ T.act_mul q _ w y x)
  · exact ⟨1, Submonoid.one_mem _, congrArg _ ((T.act_mul q _ y w x).symm.trans (h1 q P x))⟩

end Families

/-- The `A(G)`-module `h^q(X, A)`. -/
abbrev module (q : ℤ) (P : GTopPair G) : Module (LieBurnsideRing G) ((h.h q).obj (op P)) :=
  Module.compHom _ (T.act q P)

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- **Proposition IV.(10.3) for cohomology, second part**: if the groups `h^*[𝔉₁, 𝔉₂](X, A)` have no
torsion prime to `p`, then the canonical map
`h^*[𝔉₁, 𝔉₂](X, A)_(p) → h^*[𝔉₁, 𝔉₂](X, A)_q`, `q = q(H, p)`, is an isomorphism. -/
theorem bijective_localizedToLocalized (hT : T.IsRestrictionCompatible) (hh : h.IsAdditive)
    (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (hc : ∀ K ∈ 𝔉₁, IsClosed (K : Set G))
    (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
    {H : SubgroupSpace G} [(primeIdeal H p).IsPrime]
    (hq : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ \ 𝔉₂ → primeIdeal K p = primeIdeal H p)
    (hD : ∀ q P, ∀ d ∈ notDvdSubmonoid p hp, ∀ x : (h.h q).obj (op (GTopPair.prodPair E P)),
      d • x = 0 → x = 0) (q : ℤ) (P : GTopPair G) :
    letI := T.module q (GTopPair.prodPair E P)
    Bijective (localizedToLocalized (intCast_mem_primeCompl hp H) :
      LocalizedModule (notDvdSubmonoid p hp) ((h.h q).obj (op (GTopPair.prodPair E P))) →+
        LocalizedModule (primeIdeal H p).primeCompl
          ((h.h q).obj (op (GTopPair.prodPair E P)))) := by
  let := T.module q (GTopPair.prodPair E P)
  refine TopComb.bijective_localizedToLocalized _ fun y hy => ?_
  obtain ⟨w, m, hm, h1⟩ := T.exists_separating_eq hT hh hE hc hle hp hq hD hy
  refine ⟨w, m, hm, fun x => ⟨1, Submonoid.one_mem _, congrArg _ ?_⟩⟩
  exact (T.act_mul q _ y w x).symm.trans (h1 q P x)

end OrbitTransfers

end GCohomologyTheory

end TopComb
