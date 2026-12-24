module

public import TopComb.EquivariantHomotopy.RationalFamiliesLie.LocalizedTheory
public import TopComb.EquivariantHomotopy.RationalFamiliesLie.OrbitElements
public import TopComb.EquivariantHomotopy.RationalFamiliesLie.SeparatingElements
public import TopComb.EquivariantHomotopy.LocalizationFamilies.FamilyExcision
public import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# Localization of homology with families for theories with transfers

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.10, pp. 285–287. Let `G` be a
compact Lie group and `h` an equivariant homology theory for `G`. For a closed subgroup `U` put
`h^U(X, A) = h(G/U × (X, A))`.

* `GHomologyTheory.OrbitTransfers h`: a **module structure over the Burnside rings with
  transfers** on `h`. The groups `h(X, A)` are `A(G)`-modules, the groups `h^U(X, A)` are
  `A(U)`-modules, and for `K ⊆ U` there are restrictions `r : h^U → h^K`, all natural, with
  `r(x y) = s(x) r(y)` ((10.1)), and such that `h^U → h^K → h^U` is multiplication by `[U/K]`
  ((10.2)). Here the second map is induced by `G/K → G/U`.
* `OrbitTransfers.IsRestrictionCompatible`: the element `y ∈ A(G)` acts on
  `h(G/U × (X, A)) = h^U(X, A)` as its restriction `s(y) ∈ A(U)`. This is used in the proof of
  (10.3). It does not follow from the conditions above; see `PrintedConditions.lean`.
* `OrbitTransfers.exists_separating_torsion`: let `𝔉₂ ⊆ 𝔉₁` be families and
  `q(K, p) = q(H, p)` for `K ∈ 𝔉₁ ∖ 𝔉₂`, and let `y ∉ q(H, p)`. There are `w ∈ A(G)` and an integer
  `m`, prime to `p`, such that `y w` and `m` agree on `h[𝔉₁, 𝔉₂](X, A)` up to torsion prime to `p`.
* `OrbitTransfers.isIsoOn_localize_smulHom` and `OrbitTransfers.bijective_localizedToLocalized`:
  **Proposition (10.3)**. If `h` is additive, then multiplication by `y ∉ q(H, p)` is an
  automorphism of the homology theory `h[𝔉₁, 𝔉₂]_(p)`, and `h[𝔉₁, 𝔉₂]_(p) → h[𝔉₁, 𝔉₂]_q`,
  `q = q(H, p)`, is an isomorphism.

The proof. By `LieBurnsideRing.exists_separating` there is `e ∈ A(G)` with `e² = n e`, `n` prime to
`p`, such that `φ_K(e) = n` for `K ∈ 𝔉₁ ∖ 𝔉₂` and such that `y` is invertible on the image of `e`.
Let `z = e - n`. On `h(G/K × E × (X, A))`, `K ∈ 𝔉₁ ∖ 𝔉₂`, the element `z` acts as an integral linear
combination of the elements `[K/K_j]`, `K_j ≠ K`, so its action factors through the groups for the
subgroups `K_j`. For `K ∈ 𝔉₂` the group is zero. By induction over the closed subgroups `z` has
values in the torsion prime to `p`, and this property passes from orbits to all spaces
(`TorsionTransformations.lean`). The book reduces the statement to adjacent families and uses the
filtration of the classifying space of `NK/K`; this is not needed here.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

open GTopPair LieBurnsideRing

universe v

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The integers which are not divisible by `p` do not lie in `q(H, p)`. -/
theorem LieBurnsideRing.intCast_mem_primeCompl {p : ℕ} (hp : p.Prime ∨ p = 0) (H : SubgroupSpace G)
    [(primeIdeal H p).IsPrime] (d : ℤ) (hd : d ∈ notDvdSubmonoid p hp) :
    (d : LieBurnsideRing G) ∈ (primeIdeal H p).primeCompl := fun h => hd (by
  have := mem_primeIdeal.1 h
  rwa [map_intCast, Int.cast_id] at this)

/-- The pair `G/U × (X, A)`. -/
abbrev GTopPair.orbitProd (U : SubgroupSpace G) (P : GTopPair G) : GTopPair G :=
  prodPair (ofSpace (G ⧸ U.toSubgroup)) P

/-- The map `G/K × (X, A) → G/U × (X, A)` for `K ⊆ U`. -/
abbrev GTopPair.orbitProdMap {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup)
    (P : GTopPair G) : orbitProd K P ⟶ orbitProd U P :=
  prodMap (ofMap (cosetMap hKU)) (𝟙 P)

namespace GHomologyTheory

/-- **Homology theories with transfers** (tom Dieck, *Transformation Groups*, p. 285). The homology
theory `h` is a module over the Burnside ring `A(G)`, the groups `h^U(X, A) = h(G/U × (X, A))`,
`U ⊆ G` a closed subgroup, are modules over `A(U)`, and there are restrictions
`r : h^U(X, A) → h^K(X, A)` for `K ⊆ U`. All data are natural in `(X, A)`. The restrictions satisfy
(10.1) and, together with the homomorphisms `h^K(X, A) → h^U(X, A)` induced by `G/K → G/U`,
(10.2). -/
structure OrbitTransfers (h : GHomologyTheory.{v} G) where
  /-- The action of `A(G)` on `h_q(X, A)`. -/
  act : ∀ q P, LieBurnsideRing G →+* AddMonoid.End ((h.h q).obj P)
  map_act : ∀ q {P Q : GTopPair G} (f : P ⟶ Q) y x, h.map q f (act q P y x) =
    act q Q y (h.map q f x)
  d_act : ∀ q P y x, h.d q P (act (q + 1) P y x) = act q (ofSpace P.sub) y (h.d q P x)
  /-- The action of `A(U)` on `h^U_q(X, A) = h_q(G/U × (X, A))`. -/
  orbitAct : ∀ (U : SubgroupSpace G) q P,
    LieBurnsideRing U.toSubgroup →+* AddMonoid.End ((h.h q).obj (orbitProd U P))
  map_orbitAct : ∀ U q {P Q : GTopPair G} (f : P ⟶ Q) y x,
    h.map q (prodMap (𝟙 _) f) (orbitAct U q P y x) = orbitAct U q Q y (h.map q (prodMap (𝟙 _) f) x)
  /-- The restriction `r : h^U_q(X, A) → h^K_q(X, A)`. -/
  res : ∀ {K U : SubgroupSpace G} (_ : K.toSubgroup ≤ U.toSubgroup) q P,
    (h.h q).obj (orbitProd U P) →+ (h.h q).obj (orbitProd K P)
  map_res : ∀ {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup) q {P Q : GTopPair G}
    (f : P ⟶ Q) x, h.map q (prodMap (𝟙 _) f) (res hKU q P x) =
      res hKU q Q (h.map q (prodMap (𝟙 _) f) x)
  /-- Display (10.1). -/
  res_orbitAct : ∀ {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup) q P y x,
    res hKU q P (orbitAct U q P y x) = orbitAct K q P (resOfLE hKU y) (res hKU q P x)
  /-- Display (10.2). -/
  map_orbitProdMap_res : ∀ {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup) q P x,
    h.map q (orbitProdMap hKU P) (res hKU q P x) = orbitAct U q P (orbitIn K U) x

namespace OrbitTransfers

variable {h : GHomologyTheory.{v} G} (T : h.OrbitTransfers)

/-- The element `y ∈ A(G)` acts on `h(G/U × (X, A)) = h^U(X, A)` as its restriction
`s(y) ∈ A(U)`, for all closed subgroups `U`. -/
def IsRestrictionCompatible : Prop :=
  ∀ (U : SubgroupSpace G) q P y x, T.act q (orbitProd U P) y x =
    T.orbitAct U q P (resSubgroup U y) x

/-- **Multiplication by `y ∈ A(G)`** as an endomorphism of the homology theory `h`. -/
def smulHom (y : LieBurnsideRing G) : Hom h h where
  app q :=
    { app := fun P => AddCommGrpCat.ofHom (T.act q P y)
      naturality := fun P Q f => by
        ext x
        exact (T.map_act q f y x).symm }
  comm q P := by
    ext x
    exact T.d_act q P y x

/-- The transformation `smulHom y` is the action of `y`. -/
theorem smulHom_app (y : LieBurnsideRing G) (q : ℤ) (P : GTopPair G) (x : (h.h q).obj P) :
    ((T.smulHom y).app q).app P x = T.act q P y x := rfl

/-- The integer `n ∈ A(G)` acts as multiplication by `n`. -/
theorem act_intCast (q : ℤ) (P : GTopPair G) (n : ℤ) (x : (h.h q).obj P) :
    T.act q P (n : LieBurnsideRing G) x = n • x := by
  rw [map_intCast]
  rfl

/-- `(y z) x = y (z x)`. -/
theorem act_mul (q : ℤ) (P : GTopPair G) (y z : LieBurnsideRing G) (x : (h.h q).obj P) :
    T.act q P (y * z) x = T.act q P y (T.act q P z x) := by
  rw [map_mul]
  rfl

/-- `(y - z) x = y x - z x`. -/
theorem act_sub (q : ℤ) (P : GTopPair G) (y z : LieBurnsideRing G) (x : (h.h q).obj P) :
    T.act q P (y - z) x = T.act q P y x - T.act q P z x := by
  rw [map_sub]
  rfl

/-- `0 x = 0` for `0 ∈ A(U)`. -/
theorem orbitAct_zero (U : SubgroupSpace G) (q : ℤ) (P : GTopPair G)
    (x : (h.h q).obj (orbitProd U P)) : T.orbitAct U q P 0 x = 0 := by
  rw [map_zero]
  rfl

/-- `(y + z) x = y x + z x` for `y, z ∈ A(U)`. -/
theorem orbitAct_add (U : SubgroupSpace G) (q : ℤ) (P : GTopPair G)
    (y z : LieBurnsideRing U.toSubgroup) (x : (h.h q).obj (orbitProd U P)) :
    T.orbitAct U q P (y + z) x = T.orbitAct U q P y x + T.orbitAct U q P z x := by
  rw [map_add]
  rfl

/-- `(-y) x = -(y x)` for `y ∈ A(U)`. -/
theorem orbitAct_neg (U : SubgroupSpace G) (q : ℤ) (P : GTopPair G)
    (y : LieBurnsideRing U.toSubgroup) (x : (h.h q).obj (orbitProd U P)) :
    T.orbitAct U q P (-y) x = -T.orbitAct U q P y x := by
  rw [map_neg]
  rfl

variable {D : Submonoid ℤ}

/-- If `z² = n z` in `A(G)`, then multiplication by `z` has the same property. -/
theorem isQuasiIdempotent_smulHom {z : LieBurnsideRing G} {n : ℤ} (hn : n ∈ D)
    (hz : z * z = n * z) : (T.smulHom z).IsQuasiIdempotent D :=
  ⟨n, hn, fun q P x => by
    change T.act q P z (T.act q P z x) = n • T.act q P z x
    rw [← T.act_mul, hz, T.act_mul, T.act_intCast]⟩

/-- **The action on orbits.** Let `z ∈ A(G)` with `z² = n z`, `n ∈ D`, and let `𝔉₁` be a set of
closed subgroups which contains the closed subgroups of its members, such that for `K ∈ 𝔉₁` either
`h(G/K × P) = 0` or `φ_K(z) = 0`. Then `z` has values in the `D`-torsion on `h(G/K × P)` for all
`K ∈ 𝔉₁`. -/
theorem isTorsionOn_orbitProd (hT : T.IsRestrictionCompatible) {z : LieBurnsideRing G} {n : ℤ}
    (hn : n ∈ D) (hz : z * z = n * z) {𝔉₁ : Set (Subgroup G)}
    (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁) {P : GTopPair G}
    (hP : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ →
      (∀ q, Subsingleton ((h.h q).obj (orbitProd K P))) ∨ mark K z = 0)
    (K : SubgroupSpace G) (hK : K.toSubgroup ∈ 𝔉₁) :
    (T.smulHom z).IsTorsionOn D (orbitProd K P) := by
  suffices ∀ L : Subgroup G, ∀ K : SubgroupSpace G, K.toSubgroup = L → L ∈ 𝔉₁ →
      (T.smulHom z).IsTorsionOn D (orbitProd K P) from this _ K rfl hK
  intro L
  induction L using (wellFounded_isClosed_lt hG.out).induction with
  | _ L ih =>
    rintro K rfl hK
    rcases hP K hK with h0 | h0
    · exact fun q x => ⟨1, D.one_mem, by
        rw [(h0 q).elim x 0, map_zero, smul_zero]⟩
    refine (T.isQuasiIdempotent_smulHom hn hz).isTorsionOn fun q x => ?_
    change ∃ d ∈ D, d • T.act q (orbitProd K P) z (T.act q (orbitProd K P) z x) = 0
    rw [hT K q P z x]
    have key := mem_closure_orbitIn K ((mark_top_resSubgroup K z).trans h0)
    generalize resSubgroup K z = y at key
    induction key using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨M, hM, rfl⟩ := hy
      obtain ⟨d, hd, h1⟩ := ih M.toSubgroup ⟨M.isClosed, hM⟩ M rfl
        (hle _ hK _ hM.le M.isClosed) q (T.res hM.le q P x)
      refine ⟨d, hd, ?_⟩
      rw [← T.map_orbitProdMap_res hM.le, ← T.map_act, ← map_zsmul]
      exact (congrArg (h.map q (orbitProdMap hM.le P)) h1).trans (map_zero _)
    | zero => exact ⟨1, D.one_mem, by rw [T.orbitAct_zero, map_zero, smul_zero]⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨d, hd, h1⟩ := hy
      obtain ⟨d', hd', h2⟩ := hy'
      refine ⟨d' * d, D.mul_mem hd' hd, ?_⟩
      rw [T.orbitAct_add, map_add, smul_add, mul_smul, h1, smul_zero, zero_add,
        mul_comm, mul_smul, h2, smul_zero]
    | neg y _ hy =>
      obtain ⟨d, hd, h1⟩ := hy
      exact ⟨d, hd, by rw [T.orbitAct_neg, map_neg, smul_neg, h1, neg_zero]⟩

/-! ### Homology with families -/

section Families

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

omit [CompactSpace G] [T2Space G] hG in
/-- `h_q[𝔉₁, 𝔉₂](G/K × X) = 0` for `K ∈ 𝔉₂`. -/
theorem _root_.TopComb.GHomologyTheory.subsingleton_orbitProd_of_isFamilyPair
    (h : GHomologyTheory.{v} G) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) {K : SubgroupSpace G}
    (hK : K.toSubgroup ∈ 𝔉₂) (Y : Type) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (q : ℤ) : Subsingleton ((h.h q).obj (orbitProd K (prodPair E (ofSpace Y)))) := by
  have h1 : IsFamilyNumerable 𝔉₂ ((G ⧸ K.toSubgroup) × Y) :=
    (isFamilyNumerable_quotient (G := G) hK).comap ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩
  have h2 := h.subsingleton_prodPair_of_isFamilyExcisive hE (ofSpace ((G ⧸ K.toSubgroup) × Y))
    ⟨ContinuousMap.const _ 1, ⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl, fun _ hx => hx.elim,
      fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ hx => (lt_irrefl _ hx).elim, ⊤,
      fun _ => ⟨fun _ => by norm_num, fun _ => trivial⟩, h1.comap (inclMap ⊤)⟩ q
  refine (h.bijective_map_of_inverse q (P := orbitProd K (prodPair E (ofSpace Y)))
    (Q := prodPair E (ofSpace ((G ⧸ K.toSubgroup) × Y)))
    ⟨⟨⟨fun p => (p.2.1, (p.1, p.2.2)), by fun_prop⟩, fun _ _ => rfl⟩, ?_⟩
    ⟨⟨⟨fun p => (p.2.1, (p.1, p.2.2)), by fun_prop⟩, fun _ _ => rfl⟩, ?_⟩
    (fun _ => rfl) fun _ => rfl).1.subsingleton
  · intro p hp
    exact Or.inl ((hp.resolve_left fun h => h).resolve_right fun h => h)
  · intro p hp
    exact Or.inr (Or.inl (hp.resolve_right fun h => h))

/-- **The action on homology with families.** Let `h` be additive, `𝔉₁` a set of closed subgroups
which contains the closed subgroups of its members, and `(E₁, E₂)` a pair of classifying spaces for
`𝔉₁` and `𝔉₂`. Let `z ∈ A(G)` with `z² = n z`, `n ∈ D`, and `φ_K(z) = 0` for all `K ∈ 𝔉₁ ∖ 𝔉₂`. Then
`z` has values in the `D`-torsion of `h[𝔉₁, 𝔉₂](X, A)` for all `(X, A)`. -/
theorem isTorsionOn_prodPair (hT : T.IsRestrictionCompatible) (hh : h.IsAdditive)
    (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (hc : ∀ K ∈ 𝔉₁, IsClosed (K : Set G))
    (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁) {z : LieBurnsideRing G} {n : ℤ}
    (hn : n ∈ D) (hz : z * z = n * z)
    (hm : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ \ 𝔉₂ → mark K z = 0) (P : GTopPair G) :
    (T.smulHom z).IsTorsionOn D (prodPair E P) := by
  classical
  have h1 : ((T.smulHom z).relative E hE.halo).IsQuasiIdempotent D := by
    obtain ⟨m, hm, h2⟩ := T.isQuasiIdempotent_smulHom hn hz
    exact ⟨m, hm, fun q P x => h2 q (prodPair E P) x⟩
  have h2 : ((T.smulHom z).relative E hE.halo).IsTorsionOn D
      (prodPair (ofSpace E.carrier) P) := by
    refine Hom.IsTorsionOn.of_isFamilyNumerable h1 (hh.relative E hE.halo)
      hE.space.isFamilyNumerable (fun K hK Y _ _ _ f => ?_) (P := prodPair (ofSpace E.carrier) P)
      ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩
    have h3 := T.isTorsionOn_orbitProd hT hn hz hle (P := prodPair E (ofSpace Y))
      (fun L hL => or_iff_not_imp_left.2 fun h0 => hm L ⟨hL, fun h' =>
        h0 (h.subsingleton_orbitProd_of_isFamilyPair hE h' Y)⟩) (.mk K (hc K hK)) hK
    refine h3.of_retract (P := prodPair E (ofSpace Y))
      ⟨⟨⟨fun p => (f p.2, p), by fun_prop⟩, fun g p => Prod.ext (f.map_smul g p.2) rfl⟩,
        fun p hp => Or.inr hp⟩
      ⟨⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩, fun p hp => hp.resolve_left fun h => h⟩ ?_
    exact .refl _
  refine Hom.IsTorsionOn.of_retract (Q := prodPair E (prodPair (ofSpace E.carrier) P)) h2
    ⟨⟨⟨fun p => (p.1, (p.1, p.2)), by fun_prop⟩, fun _ _ => rfl⟩,
      fun p hp => hp.imp id fun h => Or.inr h⟩
    ⟨⟨⟨fun p => (p.1, p.2.2), by fun_prop⟩, fun _ _ => rfl⟩,
      fun p hp => hp.imp id fun h => h.resolve_left fun h => h⟩ ?_
  exact .refl _

variable (hT : T.IsRestrictionCompatible) (hh : h.IsAdditive) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
  (hc : ∀ K ∈ 𝔉₁, IsClosed (K : Set G))
  (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
  {H : SubgroupSpace G} (hq : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ \ 𝔉₂ →
    primeIdeal K p = primeIdeal H p)
include hT hh hE hc hle hp hq

/-- Let `q(K, p) = q(H, p)` for `K ∈ 𝔉₁ ∖ 𝔉₂`. For `y ∉ q(H, p)` there are `w ∈ A(G)` and an integer
`m`, prime to `p`, such that `y w` and `m` agree on `h[𝔉₁, 𝔉₂](X, A)` up to torsion prime to `p`. -/
theorem exists_separating_torsion {y : LieBurnsideRing G} (hy : y ∉ primeIdeal H p) :
    ∃ w : LieBurnsideRing G, ∃ m ∈ notDvdSubmonoid p hp, ∀ q P (x : (h.h q).obj (prodPair E P)),
      ∃ d ∈ notDvdSubmonoid p hp, d • T.act q _ (y * w) x = d • m • x := by
  obtain ⟨e, w, n, m, hn, hm, h1, -, h2, h3⟩ := exists_separating hp y
  refine ⟨w, m, hm, fun q P x => ?_⟩
  have h4 : (e - n) * (e - n) = ((-n : ℤ) : LieBurnsideRing G) * (e - n) := by
    push_cast
    linear_combination h2
  obtain ⟨d, hd, h5⟩ := T.isTorsionOn_prodPair hT hh hE hc hle (D := notDvdSubmonoid p hp)
    (neg_mem_notDvdSubmonoid hn) h4 (fun K hK => by
      have h6 : ¬ (p : ℤ) ∣ mark K y := fun h => hy (hq K hK ▸ mem_primeIdeal.2 h)
      rw [map_sub, h1 K h6, map_intCast, Int.cast_id, sub_self]) P q x
  have h5 : d • T.act q _ e x = d • n • x := by
    have h5 : d • T.act q (prodPair E P) (e - n) x = 0 := h5
    rwa [T.act_sub, T.act_intCast, smul_sub, sub_eq_zero] at h5
  refine ⟨d * n, Submonoid.mul_mem _ hd hn, ?_⟩
  calc (d * n) • T.act q _ (y * w) x = T.act q _ (y * w) (d • n • x) := by
        rw [mul_smul, map_zsmul, map_zsmul]
    _ = d • T.act q _ (y * w * e) x := by rw [← h5, map_zsmul, T.act_mul q _ (y * w) e]
    _ = d • m • T.act q _ e x := by rw [h3, T.act_mul, T.act_intCast]
    _ = (d * n) • m • x := by rw [smul_comm d m, h5, mul_smul, smul_comm m d, smul_comm m n]

/-- **Proposition IV.(10.3), first part**: multiplication by `y ∉ q(H, p)` is an automorphism of the
homology theory `h[𝔉₁, 𝔉₂]_(p)`. -/
theorem isIsoOn_localize_smulHom {y : LieBurnsideRing G} (hy : y ∉ primeIdeal H p)
    (P : GTopPair G) : (((T.smulHom y).relative E hE.halo).localize
      (notDvdSubmonoid p hp)).IsIsoOn P := by
  obtain ⟨w, m, hm, h1⟩ := T.exists_separating_torsion hT hh hE hc hle hp hq hy
  intro q
  refine bijective_localizeHom_of_torsion _ (f := T.act q (prodPair E P) y)
    (w := T.act q (prodPair E P) w) (fun x => ?_) hm fun x => ?_
  · exact (T.act_mul q _ y w x).symm.trans (mul_comm y w ▸ T.act_mul q _ w y x)
  · obtain ⟨d, hd, h2⟩ := h1 q P x
    exact ⟨d, hd, (congrArg (d • ·) (T.act_mul q _ y w x)).symm.trans h2⟩

end Families

/-- The `A(G)`-module `h_q(X, A)`. -/
abbrev module (q : ℤ) (P : GTopPair G) : Module (LieBurnsideRing G) ((h.h q).obj P) :=
  Module.compHom _ (T.act q P)

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- **Proposition IV.(10.3), second part**: the canonical map
`h[𝔉₁, 𝔉₂](X, A)_(p) → h[𝔉₁, 𝔉₂](X, A)_q`, `q = q(H, p)`, is an isomorphism. -/
theorem bijective_localizedToLocalized (hT : T.IsRestrictionCompatible) (hh : h.IsAdditive)
    (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (hc : ∀ K ∈ 𝔉₁, IsClosed (K : Set G))
    (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
    {H : SubgroupSpace G} [(primeIdeal H p).IsPrime]
    (hq : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ \ 𝔉₂ → primeIdeal K p = primeIdeal H p)
    (q : ℤ) (P : GTopPair G) :
    letI := T.module q (prodPair E P)
    Bijective (localizedToLocalized (intCast_mem_primeCompl hp H) :
      LocalizedModule (notDvdSubmonoid p hp) ((h.h q).obj (prodPair E P)) →+
        LocalizedModule (primeIdeal H p).primeCompl ((h.h q).obj (prodPair E P))) := by
  let := T.module q (prodPair E P)
  refine TopComb.bijective_localizedToLocalized _ fun y hy => ?_
  obtain ⟨w, m, hm, h1⟩ := T.exists_separating_torsion hT hh hE hc hle hp hq hy
  refine ⟨w, m, hm, fun x => ?_⟩
  obtain ⟨d, hd, h2⟩ := h1 q P x
  refine ⟨d, hd, ?_⟩
  rw [T.act_mul] at h2
  exact h2

end OrbitTransfers

end GHomologyTheory

end TopComb
