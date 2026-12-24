module

public import TopComb.EquivariantHomotopy.FamilyHomology.Relative

/-!
# Additivity for pairs

An additive equivariant homology theory takes disjoint unions of pairs of `G`-spaces to direct sums
(`GHomologyTheory.IsAdditive.pair`), by the five lemma for the direct sum of the long exact
sequences. Consequently the theory `h_q(E × (X, A))` is additive if `h` is
(`GHomologyTheory.IsAdditive.relative`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe v u

/-- A direct sum of exact sequences is exact. -/
theorem exact_directSum_map {J : Type*} {A B C : J → Type*} [∀ j, AddCommGroup (A j)]
    [∀ j, AddCommGroup (B j)] [∀ j, AddCommGroup (C j)] {f : ∀ j, A j →+ B j}
    {g : ∀ j, B j →+ C j} (hfg : ∀ j, Exact (f j) (g j)) :
    Exact (DirectSum.map f) (DirectSum.map g) := by
  classical
  intro y
  refine ⟨fun hy => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have hy' : ∀ j, g j (y j) = 0 := fun j => by
      have := DFunLike.congr_fun hy j
      rwa [DirectSum.map_apply] at this
    choose x hx using fun j => (hfg j (y j)).1 (hy' j)
    refine ⟨DirectSum.mk A (DFinsupp.support y) fun j => x j, ?_⟩
    ext j
    rw [DirectSum.map_apply]
    by_cases hj : j ∈ DFinsupp.support y
    · rw [DirectSum.mk_apply_of_mem hj]
      exact hx j
    · rw [DirectSum.mk_apply_of_notMem hj, map_zero]
      exact (DFinsupp.notMem_support_iff.1 hj).symm
  · rw [← hx]
    ext j
    rw [DirectSum.map_apply, DirectSum.map_apply, (hfg j).apply_apply_eq_zero]
    rfl

theorem toAddMonoid_map_apply {J : Type*} [DecidableEq J] {A B : J → Type*} {C C' : Type*}
    [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    [AddCommGroup C] [AddCommGroup C'] {f : ∀ j, A j →+ B j} {g : ∀ j, B j →+ C}
    {f' : ∀ j, A j →+ C'} {g' : C' →+ C} (hfg : ∀ j z, g j (f j z) = g' (f' j z))
    (z : DirectSum J A) :
    DirectSum.toAddMonoid g (DirectSum.map f z) = g' (DirectSum.toAddMonoid f' z) := by
  refine DFunLike.congr_fun (f := (DirectSum.toAddMonoid g).comp (DirectSum.map f))
    (g := g'.comp (DirectSum.toAddMonoid f')) (DirectSum.addHom_ext fun j z => ?_) z
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DirectSum.map_of,
    DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, hfg]

/-- The direct sum of long exact sequences. -/
def LongExactSeq.directSum {J : Type u} (S : J → LongExactSeq.{v}) : LongExactSeq.{max u v} where
  A q := DirectSum J fun j => (S j).A q
  X q := DirectSum J fun j => (S j).X q
  P q := DirectSum J fun j => (S j).P q
  i q := DirectSum.map fun j => (S j).i q
  j q := DirectSum.map fun j => (S j).j q
  d q := DirectSum.map fun j => (S j).d q
  exact_A q := exact_directSum_map fun j => (S j).exact_A q
  exact_X q := exact_directSum_map fun j => (S j).exact_X q
  exact_P q := exact_directSum_map fun j => (S j).exact_P q

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace GHomologyTheory

open GTopPair

/-- The `G`-subspace `⨿_j A_j` of `⨿_j X_j`. -/
def sigmaSub {J : Type u} (P : J → GTopPair G) : SubMulAction G (Σ j, (P j).carrier) where
  carrier := {z | z.2 ∈ (P z.1).sub}
  smul_mem' g z hz := (P z.1).sub.smul_mem g hz

/-- The disjoint union of a family of pairs of `G`-spaces. -/
abbrev sigmaPair {J : Type u} (P : J → GTopPair G) : GTopPair G where
  carrier := Σ j, (P j).carrier
  sub := sigmaSub P

/-- The inclusion of a summand of a disjoint union of pairs of `G`-spaces. -/
abbrev sigmaPairIncl {J : Type u} (P : J → GTopPair G) (j : J) : P j ⟶ sigmaPair P where
  toMap :=
    { toFun := fun x => ⟨j, x⟩
      continuous_toFun := continuous_sigmaMk (σ := fun j => (P j).carrier) (i := j)
      map_smul' := fun _ _ => rfl }
  mapsTo _ hx := hx

open scoped Classical in
/-- An additive homology theory takes disjoint unions of pairs to direct sums:
`⨁_j h_q(X_j, A_j) ≅ h_q(⨿_j X_j, ⨿_j A_j)`. -/
theorem IsAdditive.pair {h : GHomologyTheory.{v} G} (hh : h.IsAdditive) (q : ℤ) {J : Type u}
    (P : J → GTopPair G) :
    Bijective (DirectSum.toAddMonoid (β := fun j => (h.h q).obj (P j))
      fun j => h.map q (sigmaPairIncl P j)) := by
  let φ : LongExactSeq.Hom (LongExactSeq.directSum fun j => h.longExactSeq (P j))
      (h.longExactSeq (sigmaPair P)) :=
    { a := fun q => DirectSum.toAddMonoid (β := fun j => (h.h q).obj (ofSpace (P j).sub))
        fun j => h.map q (ofMap (subMap (sigmaPairIncl P j)))
      x := fun q => DirectSum.toAddMonoid (β := fun j => (h.h q).obj (ofSpace (P j).carrier))
        fun j => h.map q (ofMap (sigmaPairIncl P j).toMap)
      p := fun q => DirectSum.toAddMonoid (β := fun j => (h.h q).obj (P j))
        fun j => h.map q (sigmaPairIncl P j)
      comm_i := fun q => toAddMonoid_map_apply (A := fun j => (h.h q).obj (ofSpace (P j).sub))
        (B := fun j => (h.h q).obj (ofSpace (P j).carrier)) fun j z =>
        (h.map_map q (fromSub (P j)) (ofMap (sigmaPairIncl P j).toMap) z).trans
          (h.map_map q (ofMap (subMap (sigmaPairIncl P j))) (fromSub (sigmaPair P)) z).symm
      comm_j := fun q => toAddMonoid_map_apply
        (A := fun j => (h.h q).obj (ofSpace (P j).carrier))
        (B := fun j => (h.h q).obj (P j)) fun j z =>
        (h.map_map q (toPair (P j)) (sigmaPairIncl P j) z).trans
          (h.map_map q (ofMap (sigmaPairIncl P j).toMap) (toPair (sigmaPair P)) z).symm
      comm_d := fun q => toAddMonoid_map_apply (A := fun j => (h.h (q + 1)).obj (P j))
        (B := fun j => (h.h q).obj (ofSpace (P j).sub)) (g' := h.d q (sigmaPair P)) fun j z =>
        (h.d_map q (sigmaPairIncl P j) z).symm }
  refine φ.bijective_P (fun q => ?_) (fun q => hh q J fun j => (P j).carrier) q
  -- the subspace of the disjoint union is the disjoint union of the subspaces
  let S := sigmaSub P
  have hcont : Continuous fun z : S => (⟨z.1.1, z.1.2, z.2⟩ : Σ j, (P j).sub) := by
    refine continuous_iff_continuousAt.2 fun ⟨⟨j, x⟩, hx⟩ => ?_
    have he : Topology.IsOpenEmbedding fun y : (P j).sub => (⟨⟨j, y.1⟩, y.2⟩ : S) := by
      refine .of_continuous_injective_isOpenMap
        (((continuous_sigmaMk (σ := fun j => (P j).carrier) (i := j)).comp
          continuous_subtype_val).subtype_mk _)
        (fun y y' h => Subtype.ext (eq_of_heq (Sigma.mk.inj (Subtype.mk.inj h)).2)) fun U hU => ?_
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨Sigma.mk j '' V,
        isOpenMap_sigmaMk (σ := fun j => (P j).carrier) (i := j) V hV, Set.ext fun z => ?_⟩
      constructor
      · rintro ⟨y, hy, hyz⟩
        have hz := z.2
        obtain ⟨z, hz'⟩ := z
        obtain rfl : (⟨j, y⟩ : Σ j, (P j).carrier) = z := hyz
        exact ⟨⟨y, hz⟩, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.1, hy, rfl⟩
    exact (he.continuousAt_iff (x := ⟨x, hx⟩)).1
      (continuous_sigmaMk (σ := fun j => (P j).sub) (i := j)).continuousAt
  let a : sigmaSpace (G := G) (fun j => (P j).sub) ⟶ ofSpace S :=
    ofMap ⟨⟨fun z : Σ j, (P j).sub => (⟨⟨z.1, z.2.1⟩, z.2.2⟩ : S), (continuous_sigma fun j =>
      (continuous_sigmaMk (σ := fun j => (P j).carrier) (i := j)).comp
        continuous_subtype_val).subtype_mk _⟩, fun _ _ => rfl⟩
  let b : (ofSpace S : GTopPair G) ⟶ sigmaSpace fun j => (P j).sub :=
    ofMap ⟨⟨_, hcont⟩, fun _ _ => rfl⟩
  have ha := h.bijective_map_of_inverse q a b (fun _ => rfl) fun _ => rfl
  have e : ⇑(DirectSum.toAddMonoid (β := fun j => (h.h q).obj (ofSpace (P j).sub))
      fun j => h.map q (ofMap (subMap (sigmaPairIncl P j)))) = h.map q a ∘
        DirectSum.toAddMonoid (β := fun j => (h.h q).obj (ofSpace (P j).sub))
          fun j => h.map q (sigmaIncl (fun j => (P j).sub) j) := by
    refine funext fun z => DFunLike.congr_fun (g := (h.map q a).comp _)
      (DirectSum.addHom_ext fun j z => ?_) z
    rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, map_map]
    rfl
  change Bijective (DirectSum.toAddMonoid (β := fun j => (h.h q).obj (ofSpace (P j).sub))
      fun j => h.map q (ofMap (subMap (sigmaPairIncl P j))))
  rw [e]
  exact ha.comp (hh q J fun j => (P j).sub)

/-- If `h` is an additive homology theory, then so is `h_q(E × (X, A))`. -/
theorem IsAdditive.relative {h : GHomologyTheory.{v} G} (hh : h.IsAdditive) (E : GTopPair G)
    (hE : IsGHaloRetract E.sub) : (h.relative E hE).IsAdditive := by
  classical
  intro q J X _ _ _
  let P : J → GTopPair G := fun j => prodPair E (ofSpace (X j))
  have hc : Continuous fun p : E.carrier × (Σ j, X j) =>
      (⟨p.2.1, p.1, p.2.2⟩ : Σ j, E.carrier × X j) := by
    have h1 : Continuous fun p : E.carrier × (Σ j, X j) => Homeomorph.sigmaProdDistrib p.swap :=
      (Homeomorph.continuous _).comp continuous_swap
    have h2 : Continuous fun z : Σ j, X j × E.carrier =>
        (⟨z.1, z.2.swap⟩ : Σ j, E.carrier × X j) := continuous_sigma fun j =>
      (continuous_sigmaMk (σ := fun j => E.carrier × X j) (i := j)).comp continuous_swap
    exact h2.comp h1
  let a : sigmaPair P ⟶ prodPair E (sigmaSpace X) :=
    ⟨⟨⟨fun z => (z.2.1, ⟨z.1, z.2.2⟩), continuous_sigma fun j => continuous_fst.prodMk
      ((continuous_sigmaMk (σ := X)).comp continuous_snd)⟩, fun _ _ => rfl⟩,
      fun z hz => Or.inl (hz.resolve_right fun h => h)⟩
  let b : prodPair E (sigmaSpace X) ⟶ sigmaPair P :=
    ⟨⟨⟨_, hc⟩, fun _ _ => rfl⟩, fun p hp => Or.inl (hp.resolve_right fun h => h)⟩
  have ha := h.bijective_map_of_inverse q a b (fun _ => rfl) fun _ => rfl
  have e : ⇑(DirectSum.toAddMonoid (β := fun j => (h.h q).obj (P j))
      fun j => h.map q (prodMap (𝟙 E) (sigmaIncl X j))) = h.map q a ∘
        DirectSum.toAddMonoid (β := fun j => (h.h q).obj (P j))
          fun j => h.map q (sigmaPairIncl P j) := by
    refine funext fun z => DFunLike.congr_fun (g := (h.map q a).comp _)
      (DirectSum.addHom_ext fun j z => ?_) z
    rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, map_map]
    rfl
  change Bijective (DirectSum.toAddMonoid (β := fun j => (h.h q).obj (P j))
      fun j => h.map q (prodMap (𝟙 E) (sigmaIncl X j)))
  rw [e]
  exact ha.comp (hh.pair q P)

end GHomologyTheory

end TopComb
