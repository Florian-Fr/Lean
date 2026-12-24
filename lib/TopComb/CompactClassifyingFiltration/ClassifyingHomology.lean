module

public import TopComb.CompactClassifyingFiltration.FreeComplex
public import TopComb.CompactClassifyingFiltration.SkeletonFiltration
public import TopComb.EquivariantHomotopy.FamilyHomology.Relative
public import TopComb.EquivariantHomotopy.FamilyHomology.AdjacentModel
public import TopComb.AdditiveInvariant.PointedClasses.FixedInducedComplexes

/-!
# Homology of the classifying space of a compact Lie group

Let `W` be a compact Lie group and `EW` a classifying space for free numerable `W`-spaces. There
is a model of `EW` which is a free `W`-complex with finitely many cells `W × Dⁿ` in each dimension
(`exists_classifying_complex_lie`); Milnor's join `W * W * ⋯` is another model
(`isFamilyClassifying_milnorJoin`). For an equivariant homology theory `h` and a pair `Z` of
`W`-spaces the skeleton filtration of `Z × EW` has the first page
`h_q(Z × (E_{<n+1}, E_{<n})) ≅ ⨁ h_{q-n}(Z × W)`, one summand for each `n`-cell
(`RelGCWComplex.freeLayerEquiv`, applied to the theory `h_*(Z × -)`). For additive `h`:

* `GHomologyTheory.subsingleton_prod_classifying_lie`: if `h_{q-n}(Z × W) = 0` for all `n ≥ 0`,
  then `h_q(Z × EW) = 0`;
* `GHomologyTheory.Hom.isIsoOn_prod_classifying_lie`: a natural transformation of additive theories
  which is an isomorphism on `Z × W` is an isomorphism on `Z × EW`.

Let `H` be a closed subgroup of the compact Lie group `G` with normalizer `N`, and `W = N/H`. The
space `G ×_N EW` has a model with cells of type `G/H` only
(`exists_complex_twistedProduct_classifying`), and the same statements hold for `G ×_N EW` with
`Z × G/H` in place of `Z × W`
(`GHomologyTheory.subsingleton_prod_twistedProduct_classifying`,
`GHomologyTheory.Hom.isIsoOn_prod_twistedProduct_classifying`).

These are the uses of the filtration of `EW` in T. tom Dieck, *Transformation Groups* (de Gruyter,
1987), II (8.2) and IV (10.3).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

open GTopPair

universe v u

/-! ### Invariance under homotopy equivalences -/

section Invariance

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `G`-homotopic maps of `G`-spaces are homotopic as maps of pairs with empty subspaces. -/
theorem GTopPair.gHomotopic_ofMap {X Y : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {f₀ f₁ : EquivariantMap G X Y} (H : EquivariantHomotopic f₀ f₁) :
    GHomotopic (ofMap f₀) (ofMap f₁) :=
  let ⟨F⟩ := H
  ⟨F.toContinuousMap, F.apply_zero, F.apply_one, F.map_smul, fun _ _ h => h.elim⟩

variable {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The groups of a homology theory vanish on a `G`-space if they vanish on a homotopy equivalent
one. -/
theorem GHomologyTheory.subsingleton_of_homotopyEquiv (h : GHomologyTheory.{v} G)
    (e : EquivariantHomotopyEquiv G X Y) {q : ℤ} (hY : Subsingleton ((h.h q).obj (ofSpace Y))) :
    Subsingleton ((h.h q).obj (ofSpace X)) :=
  (h.bijective_map_of_gHomotopic q (ofMap e.toFun) (ofMap e.invFun)
    (gHomotopic_ofMap e.left_inv) (gHomotopic_ofMap e.right_inv)).1.subsingleton

/-- A transformation of homology theories which is an isomorphism on a `G`-space is one on every
homotopy equivalent `G`-space. -/
theorem GHomologyTheory.Hom.IsIsoOn.of_homotopyEquiv {h k : GHomologyTheory.{v} G}
    {t : GHomologyTheory.Hom h k} (hY : t.IsIsoOn (ofSpace Y))
    (e : EquivariantHomotopyEquiv G X Y) : t.IsIsoOn (ofSpace X) :=
  hY.of_retract (ofMap e.toFun) (ofMap e.invFun) (gHomotopic_ofMap e.left_inv)

omit [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- Two classifying spaces for the same family are homotopy equivalent. -/
theorem IsFamilyClassifying.nonempty_homotopyEquiv {𝔉 : Set (Subgroup G)}
    (hX : IsFamilyClassifying 𝔉 X) (hY : IsFamilyClassifying 𝔉 Y) :
    Nonempty (EquivariantHomotopyEquiv G X Y) :=
  ⟨hX.some.trans hY.some.symm⟩

end Invariance

/-! ### Complexes with one orbit type -/

section OneOrbitType

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The orbits `G/(g⁻¹ H g)` and `G/H` are isomorphic, by `x (g⁻¹ H g) ↦ x g⁻¹ H`. -/
def orbitConjIso (g : G) (H : Subgroup G) :
    (ofSpace (G ⧸ conjPreimage g H) : GTopPair G) ≅ ofSpace (G ⧸ H) where
  hom := ofMap ⟨⟨Quotient.lift (fun x : G => ((x * g⁻¹ : G) : G ⧸ H)) fun a b hab =>
      QuotientGroup.eq.2 (by
        have h2 := mem_conjPreimage.1 (QuotientGroup.leftRel_apply.1 hab)
        simpa [mul_assoc] using h2),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
      (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))⟩, fun a x => by
        induction x using QuotientGroup.induction_on with
        | H x => exact congrArg QuotientGroup.mk (mul_assoc a x g⁻¹)⟩
  inv := ofMap ⟨⟨Quotient.lift (fun x : G => ((x * g : G) : G ⧸ conjPreimage g H)) fun a b hab =>
      QuotientGroup.eq.2 (by
        have h2 := QuotientGroup.leftRel_apply.1 hab
        refine mem_conjPreimage.2 ?_
        simpa [mul_assoc] using h2),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
      (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))⟩, fun a x => by
        induction x using QuotientGroup.induction_on with
        | H x => exact congrArg QuotientGroup.mk (mul_assoc a x g)⟩
  hom_inv_id := hom_ext fun x => by
    induction x using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (inv_mul_cancel_right x g)
  inv_hom_id := hom_ext fun x => by
    induction x using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (mul_inv_cancel_right x g)

/-- The orbit `G/1` is `G`. -/
def orbitBotIso {H : Subgroup G} (hH : H = ⊥) :
    (ofSpace (G ⧸ H) : GTopPair G) ≅ ofSpace G where
  hom := ofMap ⟨⟨Quotient.lift id fun a b hab => by
      have h2 := QuotientGroup.leftRel_apply.1 hab
      rw [hH, Subgroup.mem_bot] at h2
      exact inv_mul_eq_one.1 h2, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
        continuous_id⟩, fun a x => by
        induction x using QuotientGroup.induction_on with
        | H x => rfl⟩
  inv := ofMap ⟨⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩, fun _ _ => rfl⟩
  hom_inv_id := hom_ext fun x => by
    induction x using QuotientGroup.induction_on with
    | H x => rfl
  inv_hom_id := rfl

variable {h k : GHomologyTheory.{v} G} {P : GTopPair G}
  (K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier))

/-- **The first page for a free complex.** If all cells are free, with finitely many of dimension
`n`, then `h_q(X_{<n+1}, X_{<n}) ≅ ⨁_j h_{q-n}(G)`, with one summand for each `n`-cell. -/
def RelGCWComplex.freeLayerEquiv (h : GHomologyTheory.{v} G) (n : ℕ) (q : ℤ) [Finite (K.cell n)]
    (hK : ∀ j, K.isotropy n j = ⊥) :
    (h.h q).obj (K.layer n) ≃+
      DirectSum (K.cell n) fun _ => (h.h (q - n)).obj (ofSpace G) :=
  (K.layerEquiv h n q (h.hasSum_of_finite _ _)).trans <|
    DFinsupp.mapRange.addEquiv fun j =>
      AddEquiv.ofBijective _ (h.bijective_map_iso (q - n) (orbitBotIso (hK j)))

/-- Let `h` be additive and let all isotropy groups of the cells of `(X, A)` be conjugate to `H`.
If `h_{q-n}(G/H) = 0` for all `n ≥ 0`, then `h_q(X, A) = 0`. -/
theorem RelGCWComplex.subsingleton_of_orbit (hh : h.IsAdditive) {H : Subgroup G}
    (hK : ∀ n j, ∃ g, K.isotropy n j = conjPreimage g H) {q : ℤ}
    (hv : ∀ n : ℕ, Subsingleton ((h.h (q - n)).obj (ofSpace (G ⧸ H)))) :
    Subsingleton ((h.h q).obj P) :=
  K.subsingleton_of_orbits hh fun n j => by
    obtain ⟨g, hg⟩ := hK n j
    have := hv n
    rw [hg]
    exact (h.bijective_map_iso (q - n) (orbitConjIso g H)).1.subsingleton

/-- Let all isotropy groups of the cells of `(X, A)` be conjugate to `H`. A transformation of
additive theories which is an isomorphism on `G/H` is an isomorphism on `(X, A)`. -/
theorem RelGCWComplex.isIsoOn_of_orbit (hh : h.IsAdditive) (hk : k.IsAdditive)
    {t : GHomologyTheory.Hom h k} {H : Subgroup G}
    (hK : ∀ n j, ∃ g, K.isotropy n j = conjPreimage g H) (ht : t.IsIsoOn (ofSpace (G ⧸ H))) :
    t.IsIsoOn P :=
  K.isIsoOn_of_orbits hh hk fun n j => by
    obtain ⟨g, hg⟩ := hK n j
    rw [hg]
    exact ht.of_iso (orbitConjIso g H)

end OneOrbitType

/-! ### The classifying space `EW` -/

/-- **Milnor's join** `G * G * ⋯` is a classifying space for the family of the trivial subgroup, for
every topological group `G`. -/
theorem isFamilyClassifying_milnorJoin {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsFamilyClassifying ({⊥} : Set (Subgroup G)) (MilnorJoin G) := by
  let L := Σ H : ({⊥} : Set (Subgroup G)), G ⧸ H.1
  let l : C(G, L) := ⟨fun g => ⟨⟨⊥, rfl⟩, (g : G ⧸ (⊥ : Subgroup G))⟩,
    (continuous_sigmaMk (σ := fun H : ({⊥} : Set (Subgroup G)) => G ⧸ H.1)
      (i := ⟨⊥, rfl⟩)).comp QuotientGroup.continuous_mk⟩
  let f : EquivariantMap G (MilnorJoin G) (FamilyClassifyingSpace ({⊥} : Set (Subgroup G))) :=
    ⟨⟨fun x => { x with label := fun n h => l (x.label n h) },
      MilnorJoin.continuous MilnorJoin.continuous_weight fun n =>
        l.continuous.comp (MilnorJoin.continuous_label n)⟩,
      fun _ _ => MilnorJoin.ext (fun _ => rfl) fun _ _ _ => rfl⟩
  refine (isFamilyClassifying_iff_contractible
    ((isFamilyNumerable_familyClassifyingSpace _).comap f)).2 fun K hK => ?_
  exact subgroupContractible_milnorJoin ((milnorJoinVertex G).comp (orbitBotIso hK).hom.toMap)

section Classifying

variable {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W]

/-- **A model of `EW` with finite skeleta.** A compact Lie group `W` has a classifying space for
free numerable `W`-spaces which is a free `W`-complex with finitely many cells in each
dimension. -/
theorem exists_classifying_complex_lie (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction W E) (_ : ContinuousSMul W E)
      (K : GCWComplex W (univ : Set E)), IsFamilyClassifying ({⊥} : Set (Subgroup W)) E ∧
        (∀ (w : W) (x : E), w • x = x → w = 1) ∧ (∀ n j, K.isotropy n j = ⊥) ∧
          ∀ n, Finite (K.cell n) := by
  obtain ⟨E, h₁, h₂, h₃, K, hc, hfree, hK, hfin, -⟩ := exists_contractible_free_complex_lie W hW
  exact ⟨E, h₁, h₂, h₃, K, K.isFamilyClassifying_of_free hfree, hfree, hK, fun n => (hfin n).1⟩

variable {h k : GHomologyTheory.{v} W} {E : Type u} [TopologicalSpace E] [MulAction W E]
  [ContinuousSMul W E]

/-- **Vanishing on `EW`.** Let `h` be an additive equivariant homology theory for the compact Lie
group `W`. If `h_{q-n}(W) = 0` for all `n ≥ 0`, then `h_q(EW) = 0`. -/
theorem GHomologyTheory.subsingleton_classifying_lie
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hE : IsFamilyClassifying ({⊥} : Set (Subgroup W)) E) (hh : h.IsAdditive) {q : ℤ}
    (hv : ∀ n : ℕ, Subsingleton ((h.h (q - n)).obj (ofSpace W))) :
    Subsingleton ((h.h q).obj (ofSpace E)) := by
  obtain ⟨E', h₁, h₂, h₃, K, hE', -, hK, -⟩ := exists_classifying_complex_lie hW
  obtain ⟨e⟩ := hE.nonempty_homotopyEquiv hE'
  refine h.subsingleton_of_homotopyEquiv e ?_
  refine RelGCWComplex.subsingleton_of_orbits (P := ofSpace E') K hh fun n j => ?_
  have h4 := hv n
  exact (h.bijective_map_iso (q - n) (orbitBotIso (hK n j))).1.subsingleton

/-- **Comparison on `EW`.** A natural transformation of additive equivariant homology theories for
the compact Lie group `W` which is an isomorphism on `W` is an isomorphism on `EW`. -/
theorem GHomologyTheory.Hom.isIsoOn_classifying_lie
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hE : IsFamilyClassifying ({⊥} : Set (Subgroup W)) E) (hh : h.IsAdditive) (hk : k.IsAdditive)
    {t : GHomologyTheory.Hom h k} (ht : t.IsIsoOn (ofSpace W)) : t.IsIsoOn (ofSpace E) := by
  obtain ⟨E', h₁, h₂, h₃, K, hE', -, hK, -⟩ := exists_classifying_complex_lie hW
  obtain ⟨e⟩ := hE.nonempty_homotopyEquiv hE'
  refine GHomologyTheory.Hom.IsIsoOn.of_homotopyEquiv ?_ e
  exact RelGCWComplex.isIsoOn_of_orbits (P := ofSpace E') K hh hk fun n j =>
    ht.of_iso (orbitBotIso (hK n j))

/-- **Vanishing on `Z × EW`** for a pair `Z` of `W`-spaces whose subspace is a halo retract, for
example empty: if `h_{q-n}(Z × W) = 0` for all `n ≥ 0`, then `h_q(Z × EW) = 0`. -/
theorem GHomologyTheory.subsingleton_prod_classifying_lie
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hE : IsFamilyClassifying ({⊥} : Set (Subgroup W)) E) (hh : h.IsAdditive) {Z : GTopPair W}
    (hZ : IsGHaloRetract Z.sub) {q : ℤ}
    (hv : ∀ n : ℕ, Subsingleton ((h.h (q - n)).obj (GTopPair.prodPair Z (ofSpace W)))) :
    Subsingleton ((h.h q).obj (GTopPair.prodPair Z (ofSpace E))) :=
  GHomologyTheory.subsingleton_classifying_lie (h := h.relative Z hZ) hW hE (hh.relative Z hZ) hv

/-- **Comparison on `Z × EW`** for a pair `Z` of `W`-spaces whose subspace is a halo retract: a
transformation of additive theories which is an isomorphism on `Z × W` is one on `Z × EW`. -/
theorem GHomologyTheory.Hom.isIsoOn_prod_classifying_lie
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hE : IsFamilyClassifying ({⊥} : Set (Subgroup W)) E) (hh : h.IsAdditive) (hk : k.IsAdditive)
    {t : GHomologyTheory.Hom h k} {Z : GTopPair W} (hZ : IsGHaloRetract Z.sub)
    (ht : t.IsIsoOn (GTopPair.prodPair Z (ofSpace W))) :
    t.IsIsoOn (GTopPair.prodPair Z (ofSpace E)) :=
  (t.relative_isIsoOn_iff hZ (ofSpace E)).1 <|
    GHomologyTheory.Hom.isIsoOn_classifying_lie hW hE (hh.relative Z hZ) (hk.relative Z hZ)
      ((t.relative_isIsoOn_iff hZ (ofSpace W)).2 ht)

end Classifying

/-! ### The space `G ×_N EW` -/

section Twisted

section Induction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}
  {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A'] [MulAction N A] [MulAction N A']
  [ContinuousConstSMul N A] [ContinuousConstSMul N A']

/-- The `G`-map `G ×_N A → G ×_N A'` induced by an `N`-map `A → A'`. -/
def twistedProductMap (f : EquivariantMap N A A') :
    EquivariantMap G (TwistedProduct N A) (TwistedProduct N A') :=
  ⟨⟨TwistedProduct.map f f.map_smul, TwistedProduct.continuous_map f.continuous⟩,
    fun g z => TwistedProduct.map_smul f f.map_smul g z⟩

omit [IsTopologicalGroup G] [ContinuousConstSMul N A] [ContinuousConstSMul N A'] in
/-- The induced map is `[g, a] ↦ [g, f(a)]`. -/
theorem twistedProductMap_mk (f : EquivariantMap N A A') (g : G) (a : A) :
    twistedProductMap f (TwistedProduct.mk g a) = TwistedProduct.mk g (f a) :=
  TwistedProduct.map_mk _ _ g a

omit [ContinuousConstSMul N A'] in
/-- `N`-homotopic maps induce `G`-homotopic maps of the spaces `G ×_N A`. -/
theorem equivariantHomotopic_twistedProductMap {f₀ f₁ : EquivariantMap N A A'}
    (H : EquivariantHomotopic f₀ f₁) :
    EquivariantHomotopic (twistedProductMap (G := G) f₀) (twistedProductMap f₁) := by
  obtain ⟨F⟩ := H
  refine ⟨⟨⟨⟨fun p => TwistedProduct.map (fun a => F (p.1, a)) (F.map_smul p.1) p.2, ?_⟩,
    fun z => ?_, fun z => ?_⟩, fun t g z => TwistedProduct.map_smul _ _ g z⟩⟩
  · refine TwistedProduct.continuous_prod_iff.2 ?_
    simp only [TwistedProduct.map_mk]
    exact TwistedProduct.continuous_mk'.comp
      ((continuous_fst.comp continuous_snd).prodMk (F.continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  · induction z using TwistedProduct.ind with
    | _ g a => exact (TwistedProduct.map_mk _ _ g a).trans ((congrArg (TwistedProduct.mk g)
        (F.apply_zero a)).trans (twistedProductMap_mk f₀ g a).symm)
  · induction z using TwistedProduct.ind with
    | _ g a => exact (TwistedProduct.map_mk _ _ g a).trans ((congrArg (TwistedProduct.mk g)
        (F.apply_one a)).trans (twistedProductMap_mk f₁ g a).symm)

/-- An `N`-homotopy equivalence `A ≃ A'` induces a `G`-homotopy equivalence
`G ×_N A ≃ G ×_N A'`. -/
def twistedProductHomotopyEquiv (e : EquivariantHomotopyEquiv N A A') :
    EquivariantHomotopyEquiv G (TwistedProduct N A) (TwistedProduct N A') where
  toFun := twistedProductMap e.toFun
  invFun := twistedProductMap e.invFun
  left_inv := by
    have h1 := equivariantHomotopic_twistedProductMap (G := G) e.left_inv
    convert h1 using 1
    · refine EquivariantMap.ext (TwistedProduct.ind fun g a => ?_)
      rw [EquivariantMap.comp_apply, twistedProductMap_mk, twistedProductMap_mk,
        twistedProductMap_mk]
      rfl
    · exact EquivariantMap.ext (TwistedProduct.ind fun g a =>
        (twistedProductMap_mk (.id N _) g a).symm)
  right_inv := by
    have h1 := equivariantHomotopic_twistedProductMap (G := G) e.right_inv
    convert h1 using 1
    · refine EquivariantMap.ext (TwistedProduct.ind fun g a => ?_)
      rw [EquivariantMap.comp_apply, twistedProductMap_mk, twistedProductMap_mk,
        twistedProductMap_mk]
      rfl
    · exact EquivariantMap.ext (TwistedProduct.ind fun g a =>
        (twistedProductMap_mk (.id N _) g a).symm)

end Induction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The isotropy group of `[g, a] ∈ G ×_N A` for a free action of `N/H` on `A` is `g H g⁻¹`. -/
theorem stabilizer_twistedProduct_mk {A : Type*} [MulAction 𝒩 A]
    [MulAction (NormalizerQuotient H) A] (hA : ∀ (n : 𝒩) (a : A), n • a =
      (n : NormalizerQuotient H) • a) (hfree : ∀ (w : NormalizerQuotient H) (a : A), w • a = a →
        w = 1) (g : G) (a : A) :
    MulAction.stabilizer G (TwistedProduct.mk g a : TwistedProduct 𝒩 A) = conjPreimage g⁻¹ H := by
  ext m
  rw [MulAction.mem_stabilizer_iff, TwistedProduct.smul_mk, TwistedProduct.mk_eq_mk_iff,
    mem_conjPreimage, inv_inv]
  constructor
  · rintro ⟨n, h1, h2⟩
    have h3 : (n : NormalizerQuotient H) = 1 := hfree _ a ((hA n a).symm.trans h2.symm)
    have h4 : (n : G) ∈ H := Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff n).1 h3)
    have h5 : g⁻¹ * m * g = (n : G)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      calc g⁻¹ * m * g * n = g⁻¹ * (m * g * n) := by group
        _ = 1 := by rw [← h1, inv_mul_cancel]
    rw [h5]
    exact H.inv_mem h4
  · intro hm
    have h4 : (g⁻¹ * m * g)⁻¹ ∈ H := H.inv_mem hm
    let n : 𝒩 := ⟨_, Subgroup.le_normalizer h4⟩
    have h3 : (n : NormalizerQuotient H) = 1 :=
      (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 h4)
    refine ⟨n, ?_, ?_⟩
    · change g = m * g * (g⁻¹ * m * g)⁻¹
      group
    · rw [hA, h3, one_smul]

/-- **A model of `G ×_N EW` with cells of one type.** Let `H` be a closed subgroup of the compact
Lie group `G` with normalizer `N`, and `W = N/H`. For a classifying space `EW` for free numerable
`W`-spaces the `G`-space `G ×_N EW` is homotopy equivalent to a `G`-complex whose cells are all of
the form `G/gHg⁻¹ × Dⁿ`. -/
theorem exists_complex_twistedProduct_classifying (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {E : Type u} [TopologicalSpace E] [MulAction 𝒩 E]
    [MulAction (NormalizerQuotient H) E] [ContinuousConstSMul 𝒩 E]
    (hE : ∀ (n : 𝒩) (a : E), n • a = (n : NormalizerQuotient H) • a)
    (hc : IsFamilyClassifying ({⊥} : Set (Subgroup (NormalizerQuotient H))) E) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : MulAction G Y) (_ : ContinuousSMul G Y)
      (K : GCWComplex G (univ : Set Y)), Nonempty (EquivariantHomotopyEquiv G
        (TwistedProduct 𝒩 E) Y) ∧ ∀ n j, ∃ g, K.isotropy n j = conjPreimage g H := by
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace 𝒩 := isCompact_iff_compactSpace.1 hNc.isCompact
  have hL : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc)
      (hH.preimage continuous_subtype_val)
  obtain ⟨E', h₁, h₂, h₃, K, hE', hfree, -, -⟩ := exists_classifying_complex_lie hL
  let φ : 𝒩 →* NormalizerQuotient H := QuotientGroup.mk' _
  have hφ : IsOpenQuotientMap φ := QuotientGroup.isOpenQuotientMap_mk
  let act : MulAction 𝒩 E' := MulAction.compHom E' φ
  have hact : ∀ (n : 𝒩) (a : E'), n • a = (n : NormalizerQuotient H) • a := fun _ _ => rfl
  have hE'' : ContinuousSMul 𝒩 E' :=
    ⟨(continuous_smul (M := NormalizerQuotient H)).comp
      ((QuotientGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨e⟩ := hc.nonempty_homotopyEquiv hE'
  -- the homotopy equivalence over `W`, regarded over `N`
  let e' : EquivariantHomotopyEquiv 𝒩 E E' :=
    { toFun := ⟨e.toFun.toContinuousMap, fun n a =>
        (congrArg e.toFun (hE n a)).trans (e.toFun.map_smul _ a)⟩
      invFun := ⟨e.invFun.toContinuousMap, fun n a =>
        (e.invFun.map_smul (n : NormalizerQuotient H) a).trans (hE n _).symm⟩
      left_inv := by
        obtain ⟨F⟩ := e.left_inv
        exact ⟨⟨⟨F.toContinuousMap, F.apply_zero, F.apply_one⟩, fun t n a =>
          (congrArg (fun b => F (t, b)) (hE n a)).trans
            ((F.map_smul t _ a).trans (hE n _).symm)⟩⟩
      right_inv := by
        obtain ⟨F⟩ := e.right_inv
        exact ⟨⟨⟨F.toContinuousMap, F.apply_zero, F.apply_one⟩, fun t n a =>
          F.map_smul t (n : NormalizerQuotient H) a⟩⟩ }
  obtain ⟨K'⟩ : Nonempty (GCWComplex G (univ : Set (TwistedProduct 𝒩 E'))) := by
    have h1 := (RelGCWComplex.inflate φ hφ hact K).induce hNc
    rw [TwistedProduct.induced_univ, TwistedProduct.induced_empty] at h1
    exact ⟨h1⟩
  refine ⟨TwistedProduct 𝒩 E', inferInstance, inferInstance, inferInstance, K',
    ⟨twistedProductHomotopyEquiv e'⟩, fun n j => ?_⟩
  rw [← RelGCWComplex.stabilizer_charMap_center]
  obtain ⟨g, a, hga⟩ := TwistedProduct.mk_surjective (K'.charMap n j (CubeDisk.center n))
  exact ⟨g⁻¹, by rw [← hga, stabilizer_twistedProduct_mk hact hfree]⟩

section Theories

variable {h k : GHomologyTheory.{v} G} {E : Type u} [TopologicalSpace E]
  [MulAction (Subgroup.normalizer (H : Set G)) E] [MulAction (NormalizerQuotient H) E]
  [ContinuousConstSMul (Subgroup.normalizer (H : Set G)) E]

/-- **Vanishing on `Z × (G ×_N EW)`.** Let `H` be a closed subgroup of the compact Lie group `G`
with normalizer `N`, `W = N/H`, and `Z` a pair of `G`-spaces whose subspace is a halo retract. If
`h` is additive and `h_{q-n}(Z × G/H) = 0` for all `n ≥ 0`, then `h_q(Z × (G ×_N EW)) = 0`. -/
theorem GHomologyTheory.subsingleton_prod_twistedProduct_classifying
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hE : ∀ (n : 𝒩) (a : E), n • a = (n : NormalizerQuotient H) • a)
    (hc : IsFamilyClassifying ({⊥} : Set (Subgroup (NormalizerQuotient H))) E)
    (hh : h.IsAdditive) {Z : GTopPair G} (hZ : IsGHaloRetract Z.sub) {q : ℤ}
    (hv : ∀ n : ℕ, Subsingleton ((h.h (q - n)).obj (GTopPair.prodPair Z (ofSpace (G ⧸ H))))) :
    Subsingleton ((h.h q).obj (GTopPair.prodPair Z (ofSpace (TwistedProduct 𝒩 E)))) := by
  obtain ⟨Y, _, _, _, K, ⟨e⟩, hK⟩ := exists_complex_twistedProduct_classifying hG hH hE hc
  refine (h.relative Z hZ).subsingleton_of_homotopyEquiv e ?_
  exact RelGCWComplex.subsingleton_of_orbit (P := ofSpace Y) K (hh.relative Z hZ) hK hv

/-- **Comparison on `Z × (G ×_N EW)`.** Let `H` be a closed subgroup of the compact Lie group `G`
with normalizer `N`, `W = N/H`, and `Z` a pair of `G`-spaces whose subspace is a halo retract. A
transformation of additive theories which is an isomorphism on `Z × G/H` is an isomorphism on
`Z × (G ×_N EW)`. -/
theorem GHomologyTheory.Hom.isIsoOn_prod_twistedProduct_classifying
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hE : ∀ (n : 𝒩) (a : E), n • a = (n : NormalizerQuotient H) • a)
    (hc : IsFamilyClassifying ({⊥} : Set (Subgroup (NormalizerQuotient H))) E)
    (hh : h.IsAdditive) (hk : k.IsAdditive) {t : GHomologyTheory.Hom h k} {Z : GTopPair G}
    (hZ : IsGHaloRetract Z.sub) (ht : t.IsIsoOn (GTopPair.prodPair Z (ofSpace (G ⧸ H)))) :
    t.IsIsoOn (GTopPair.prodPair Z (ofSpace (TwistedProduct 𝒩 E))) := by
  obtain ⟨Y, _, _, _, K, ⟨e⟩, hK⟩ := exists_complex_twistedProduct_classifying hG hH hE hc
  refine (t.relative_isIsoOn_iff hZ (ofSpace (TwistedProduct 𝒩 E))).1 ?_
  refine GHomologyTheory.Hom.IsIsoOn.of_homotopyEquiv ?_ e
  exact RelGCWComplex.isIsoOn_of_orbit (P := ofSpace Y) K (hh.relative Z hZ) (hk.relative Z hZ) hK
    ((t.relative_isIsoOn_iff hZ (ofSpace (G ⧸ H))).2 ht)

end Theories

end Twisted

end TopComb
