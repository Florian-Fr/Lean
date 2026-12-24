module

public import TopComb.AdditiveInvariant.PointedClasses.ConeHomology
public import TopComb.GCW.BorelCofibration
public import TopComb.Mackey.OrdinaryTheoryLie.OrbitDisks

/-!
# Pairs with equivariant cells of one dimension

Let `(X, A)` be a pair of `G`-spaces such that `X` is obtained from the closed subspace `A` by
attaching equivariant cells `G/K_j × Dⁿ`, `j ∈ J`, of one dimension `n`.

* `GCellAttachment.ofOrbits K n`: `(Dⁿ, S^{n-1}) × ⨿_j G/K_j` is such a pair;
* `GCellAttachment.toComplex`: `(X, A)` as a relative `G`-complex with cells of dimension `n` only;
* `GCellAttachment.orbitDiskMap`: the characteristic map
  `(Dⁿ, S^{n-1}) × ⨿_j G/K_j → (X, A)`. It induces an isomorphism in every equivariant homology
  theory (`GCellAttachment.bijective_map_orbitDiskMap`);
* `GCellAttachment.subsingleton_of_ne`: for an ordinary theory `h` which is additive for
  `J`-indexed sums, `h_q(X, A) = 0` for `q ≠ n`;
* `GCellAttachment.isAdditiveGraph_relation`: for a homomorphism of coefficient systems of ordinary
  theories `h` and `k` the correspondence `Γ_n(X, A) ⊆ h_n(X, A) × k_n(X, A)` is the graph of a
  homomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology MulAction

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair

namespace GCellAttachment

/-! ### One attachment as a relative complex -/

section ToComplex

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X} {n : ℕ}

/-- A space obtained from a closed subspace `A` by attaching `n`-cells, as a relative `G`-complex
with cells of dimension `n` only. -/
@[simps]
def toComplex (c : GCellAttachment.{u, u, u} G A univ n) (hA : IsClosed A) :
    RelGCWComplex G (univ : Set X) A where
  skeletonLT m := if m ≤ n then A else univ
  skeletonLT_zero := ite_eq_left (Nat.zero_le n)
  isGCellAttachment m := by
    rcases lt_trichotomy m n with h | rfl | h
    · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
      exact (empty.{u, u, u} G A c.smul_mem_base m).isGCellAttachment
    · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self m)]
      exact c.isGCellAttachment
    · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 (h.trans (Nat.lt_succ_self m)))]
      exact (empty.{u, u, u} G univ (fun _ _ _ => trivial) m).isGCellAttachment
  isClosed_base := hA
  iUnion_skeletonLT := eq_univ_of_forall fun x => mem_iUnion.2 ⟨n + 1, by simp⟩
  isClosed_of_inter S _ h := by simpa using h (n + 1)

end ToComplex

/-! ### Disks over orbits -/

section OfOrbits

variable [IsTopologicalGroup G] {J : Type u} (K : J → OrbitCat G) (n : ℕ)

/-- The disjoint union `⨿_j G/K_j`. -/
abbrev _root_.TopComb.OrbitSum : Type u := Σ j, G ⧸ (K j).sub

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mk_smul_one {H : Subgroup G} (g : G) : g • ((1 : G) : G ⧸ H) = (g : G ⧸ H) :=
  congrArg (QuotientGroup.mk : G → G ⧸ H) (mul_one g)

/-- The pair `(Dⁿ, S^{n-1}) × ⨿_j G/K_j` is obtained by attaching the cells `G/K_j × Dⁿ`. -/
def ofOrbits : GCellAttachment.{u, u, u} G ((diskPair n (OrbitSum K) : GTopPair G).sub :
    Set (DiskProd n (OrbitSum K))) univ n where
  ι := J
  isotropy j := (K j).sub
  isClosed_isotropy j := (K j).isClosed_sub
  charMap j := ⟨fun x => (x, ⟨j, ((1 : G) : G ⧸ (K j).sub)⟩),
    Continuous.prodMk continuous_id continuous_const⟩
  smul_charMap j g hg x := Prod.ext rfl (congrArg (Sigma.mk (β := fun j => G ⧸ (K j).sub) j)
    ((mk_smul_one g).trans (QuotientGroup.eq.2 (by simpa using hg))))
  subset := subset_univ _
  smul_mem_base _ _ hp := hp
  smul_charMap_mem _ _ _ := trivial
  charMap_mem_base _ _ hx := hx
  charMap_notMem_base _ _ hx hx' := hx.ne hx'
  injective {j j' g g' x x'} _ _ h := by
    have h1 : (⟨j, g • ((1 : G) : G ⧸ (K j).sub)⟩ : OrbitSum K) =
      ⟨j', g' • ((1 : G) : G ⧸ (K j').sub)⟩ := congrArg Prod.snd h
    obtain rfl : j = j' := congrArg Sigma.fst h1
    refine ⟨rfl, congrArg Prod.fst h, QuotientGroup.eq.1 ?_⟩
    have h2 := sigma_mk_injective h1
    rwa [mk_smul_one, mk_smul_one] at h2
  exists_eq p _ hp := by
    obtain ⟨x, j, q⟩ := p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨j, g, x, (CubeDisk.norm_lt_one_or_eq_one x).resolve_right hp, ?_⟩
    exact Prod.ext rfl (congrArg (Sigma.mk (β := fun j => G ⧸ (K j).sub) j) (mk_smul_one g))
  isClosed_of S _ _ hS := by
    let e : CubeDisk n × OrbitSum K ≃ₜ Σ j, (G ⧸ (K j).sub) × CubeDisk n :=
      (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
    have h1 : IsClosed (e.symm ⁻¹' (show Set (CubeDisk n × OrbitSum K) from S)) := by
      refine isClosed_sigma_iff.2 fun j => ?_
      have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ (K j).sub)
          (id : CubeDisk n → CubeDisk n)) :=
        (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
      refine hq.isClosed_preimage.1 ?_
      convert hS j using 1
      ext ⟨g, x⟩
      change ((x, ⟨j, (g : G ⧸ (K j).sub)⟩) : CubeDisk n × OrbitSum K) ∈ S ↔
        ((x, ⟨j, g • ((1 : G) : G ⧸ (K j).sub)⟩) : CubeDisk n × OrbitSum K) ∈ S
      rw [mk_smul_one]
    exact (e.symm.isClosed_preimage (s := (show Set (CubeDisk n × OrbitSum K) from S))).1 h1

omit [IsTopologicalGroup G] in
theorem isClosed_diskPair_sub (Y : Type u) [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] : IsClosed ((diskPair n Y : GTopPair G).sub : Set (DiskProd n Y)) :=
  (CubeDisk.isClosed_boundary n).preimage DiskProd.continuous_fst

end OfOrbits

/-! ### The characteristic map -/

section CharacteristicMap

variable [IsTopologicalGroup G] {P : GTopPair G} {n : ℕ}
  (c : GCellAttachment.{u, u, u} G (P.sub : Set P.carrier) univ n)

/-- The orbit types of the cells. -/
def orbits (j : c.ι) : OrbitCat G := ⟨c.isotropy j, c.isClosed_isotropy j⟩

/-- The point `φ_j(x)` of the characteristic map, as a fixed point of the isotropy group. -/
def fixedCharMap (j : c.ι) (x : CubeDisk n) : MulAction.fixedPoints (c.orbits j).sub P.carrier :=
  ⟨c.charMap j x, fun h => c.smul_charMap j h h.2 x⟩

omit [IsTopologicalGroup G] in
theorem continuous_fixedCharMap (j : c.ι) : Continuous (c.fixedCharMap j) :=
  (c.charMap j).continuous.subtype_mk _

/-- **The characteristic map** `(Dⁿ, S^{n-1}) × ⨿_j G/K_j → (X, A)`, `(x, g K_j) ↦ g φ_j(x)`. -/
def orbitDiskMap : (diskPair n (OrbitSum c.orbits) : GTopPair G) ⟶ P where
  toMap :=
    { toFun := fun p => (evalPair (c.orbits p.2.1).sub P).toMap
        ((p.2.2, c.fixedCharMap p.2.1 p.1) : OrbitProd _ _)
      continuous_toFun := by
        refine continuous_prod_sigma_iff.2 fun j => ?_
        have h1 : Continuous fun p : CubeDisk n × (G ⧸ (c.orbits j).sub) =>
            (p.2, c.fixedCharMap j p.1) :=
          _root_.continuous_snd.prodMk ((c.continuous_fixedCharMap j).comp _root_.continuous_fst)
        exact (evalPair (c.orbits j).sub P).toMap.continuous.comp h1
      map_smul' := fun g p => (evalPair (c.orbits p.2.1).sub P).toMap.map_smul g
        ((p.2.2, c.fixedCharMap p.2.1 p.1) : OrbitProd _ _) }
  mapsTo := by
    rintro ⟨x, j, q⟩ hx
    induction q using QuotientGroup.induction_on
    exact P.sub.smul_mem _ (c.charMap_mem_base j x hx)

theorem orbitDiskMap_apply (x : CubeDisk n) (j : c.ι) (g : G) :
    c.orbitDiskMap.toMap ((x, ⟨j, (g : G ⧸ (c.orbits j).sub)⟩) : DiskProd n _) =
      g • c.charMap j x :=
  rfl

/-- **The characteristic map of the cells induces isomorphisms** in every equivariant homology
theory. -/
theorem bijective_map_orbitDiskMap (hA : IsClosed (P.sub : Set P.carrier))
    (h : GHomologyTheory.{v} G) (q : ℤ) : Bijective (h.map q c.orbitDiskMap) := by
  refine h.bijective_map_of_isQuotientMap c.orbitDiskMap
    ((ofOrbits c.orbits n).toComplex (isClosed_diskPair_sub n _)).isGCofibration ?_ ?_ ?_ q
  · let m : P.sub ⊕ (Σ _ : c.ι, G × CubeDisk n) → DiskProd n (OrbitSum c.orbits) ⊕ P.sub :=
      Sum.elim Sum.inr fun p => Sum.inl
        (p.2.2, ⟨p.1, (p.2.1 : G ⧸ (c.orbits p.1).sub)⟩)
    have hm : Continuous m := by
      refine continuous_sum_dom.2 ⟨continuous_inr, continuous_inl.comp
        (continuous_sigma fun j => ?_)⟩
      have h1 : Continuous fun g : G => (⟨j, (g : G ⧸ (c.orbits j).sub)⟩ : OrbitSum c.orbits) :=
        (continuous_sigmaMk (σ := fun j => G ⧸ (c.orbits j).sub) (i := j)).comp
          QuotientGroup.continuous_mk
      have h2 : Continuous fun p : G × CubeDisk n =>
          (p.2, (⟨j, (p.1 : G ⧸ (c.orbits j).sub)⟩ : OrbitSum c.orbits)) :=
        _root_.continuous_snd.prodMk (h1.comp _root_.continuous_fst)
      exact h2
    refine IsQuotientMap.of_comp hm (continuous_sum_dom.2
      ⟨c.orbitDiskMap.toMap.continuous, continuous_subtype_val⟩) ?_
    have h1 := (Homeomorph.Set.univ P.carrier).isQuotientMap.comp (c.isQuotientMap_total hA)
    convert h1 using 1
    funext p
    rcases p with p | p <;> rfl
  · rintro ⟨x, j, q⟩ hx
    induction q using QuotientGroup.induction_on with
    | H g => exact (c.smul_charMap_mem_base_iff j g x).1 hx
  · rintro ⟨x, j, q⟩ ⟨x', j', q'⟩ hx hxx
    induction q using QuotientGroup.induction_on with
    | H g =>
    induction q' using QuotientGroup.induction_on with
    | H g' =>
    have hxx : g • c.charMap j x = g' • c.charMap j' x' := hxx
    have h1 := (CubeDisk.norm_lt_one_or_eq_one x).resolve_right hx
    have h2 := (CubeDisk.norm_lt_one_or_eq_one x').resolve_right fun h' =>
      hx ((c.smul_charMap_mem_base_iff j g x).1 (hxx ▸ (c.smul_charMap_mem_base_iff j' g' x').2 h'))
    obtain ⟨rfl, rfl, h3⟩ := c.injective h1 h2 hxx
    exact Prod.ext rfl (congrArg (Sigma.mk (β := fun j => G ⧸ (c.orbits j).sub) j)
      (QuotientGroup.eq.2 h3))

variable {h k : GHomologyTheory.{v} G} (hh : h.IsOrdinary) (hk : k.IsOrdinary)

include hh in
theorem _root_.TopComb.GHomologyTheory.IsOrdinary.subsingleton_orbitSum {J : Type u}
    (K : J → OrbitCat G) {q : ℤ} (hq : q ≠ 0) (hs : h.HasSum q fun j => G ⧸ (K j).sub) :
    Subsingleton ((h.h q).obj (ofSpace (OrbitSum K))) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 := hs.mem_iSup_range x
  have h2 : (⨆ j, (h.map q (GHomologyTheory.sigmaIncl (fun j => G ⧸ (K j).sub) j)).range) = ⊥ :=
    iSup_eq_bot.2 fun j => by
      have := hh q (K j).sub (K j).isClosed_sub hq
      refine AddMonoidHom.range_eq_bot_iff.2 (AddMonoidHom.ext fun y => ?_)
      rw [Subsingleton.elim y 0, map_zero, map_zero]
  exact (AddSubgroup.mem_bot).1 (h2 ▸ h1)

include c hh in
/-- For an ordinary theory which is additive for the family of the cells, `h_q(X, A) = 0` for
`q ≠ n`. -/
theorem subsingleton_of_ne (hA : IsClosed (P.sub : Set P.carrier))
    (hs : ∀ q, h.HasSum q fun j => G ⧸ (c.orbits j).sub) {q : ℤ} (hq : q ≠ n) :
    Subsingleton ((h.h q).obj P) :=
  have := h.subsingleton_diskPair
    (fun q hq => hh.subsingleton_orbitSum c.orbits hq (hs q)) n q hq
  (c.bijective_map_orbitDiskMap hA h q).2.subsingleton

/-- **The correspondence of a homomorphism of coefficient systems is a graph** on pairs with cells
of dimension `n` only, in degree `n`. -/
theorem isAdditiveGraph_relation (φ : h.coefficients ⟶ k.coefficients)
    (hA : IsClosed (P.sub : Set P.carrier)) (hs : h.HasSum 0 fun j => G ⧸ (c.orbits j).sub) :
    IsAdditiveGraph ((coefficientSpan φ hh hk).relation n P) :=
  ((coefficientSpan φ hh hk).isAdditiveGraph_iff_of_bijective c.orbitDiskMap
    (c.bijective_map_orbitDiskMap hA h n) (c.bijective_map_orbitDiskMap hA k n)
    fun _ => c.bijective_map_orbitDiskMap hA _ n).1
    ((coefficientSpan φ hh hk).isAdditiveGraph_diskPair
      (isAdditiveGraph_coefficientSpan_sigma φ hh hk c.orbits hs) n)

end CharacteristicMap

end GCellAttachment

end TopComb
