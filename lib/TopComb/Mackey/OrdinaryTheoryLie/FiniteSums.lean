module

public import TopComb.EquivariantHomotopy.FamilyHomology.Triple

/-!
# Finite disjoint unions in an equivariant homology theory

Every equivariant homology theory `h` for a topological group `G` takes *finite* disjoint unions of
`G`-spaces to direct sums; for infinite disjoint unions this is the additivity axiom.

* `GHomologyTheory.HasSum h q X`: the inclusions induce `⨁_j h_q(X_j) ≅ h_q(⨿_j X_j)`;
* `GHomologyTheory.hasSum_of_finite`: this holds for finite families;
* `GHomologyTheory.HasSum.mem_iSup_range`, `GHomologyTheory.HasSum.exists_hom`: every element of
  `h_q(⨿_j X_j)` is a sum of images of elements of the groups `h_q(X_j)`, and homomorphisms
  `h_q(X_j) → B` have a common extension to `h_q(⨿_j X_j)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G) (q : ℤ)

/-- The decomposition of an element of `h_q(Z)` for a disjoint union `Z` of two open and closed
`G`-subspaces. -/
theorem exists_add_of_isClopen {Z : Type u} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] (C D : SubMulAction G Z) (hC : IsClopen (C : Set Z))
    (hCD : ∀ z, z ∈ D ↔ z ∉ C) (x : (h.h q).obj (ofSpace Z : GTopPair G)) :
    ∃ a b, x = h.map q (ofMap (inclMap C)) a + h.map q (ofMap (inclMap D)) b := by
  have h1 : closure (D : Set Z)ᶜ ⊆ interior C := by
    have h2 : (D : Set Z)ᶜ = C := Set.ext fun z => ((hCD z).not).trans not_not
    rw [h2, hC.1.closure_eq, hC.2.interior_eq]
  let e : (ofSpace D : GTopPair G) ⟶ within D C := ⟨EquivariantMap.id G _, fun _ h => h.elim⟩
  have he : Bijective (h.map q e) := h.bijective_map_of_inverse q e
    ⟨EquivariantMap.id G _, fun y hy => ((hCD y.1).1 y.2 hy).elim⟩ (fun _ => rfl) fun _ => rfl
  obtain ⟨b, hb⟩ := ((h.excision q ⟨Z, C⟩ D h1).comp he).2 (h.map q (toPair ⟨Z, C⟩) x)
  have hb : h.map q (withinToPair D C) (h.map q e b) = h.map q (toPair ⟨Z, C⟩) x := hb
  obtain ⟨a, ha⟩ := (h.exact_map_map q ⟨Z, C⟩ (x - h.map q (ofMap (inclMap D)) b)).1 (by
    rw [map_sub, ← hb, h.map_map, h.map_map, sub_eq_zero]
    rfl)
  exact ⟨a, b, by rw [show h.map q (ofMap (inclMap C)) a = _ from ha, sub_add_cancel]⟩

/-- Elements of `h_q(Z)` are sums of elements of `h_q` of the fibres of an invariant locally
constant function with finitely many values. -/
theorem mem_iSup_range_of_finset {J : Type*} (s : Finset J) :
    ∀ {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
      (Y : J → SubMulAction G Z), (∀ j, IsClopen (Y j : Set Z)) → (∀ z, ∃ j ∈ s, z ∈ Y j) →
      (∀ i j z, z ∈ Y i → z ∈ Y j → i = j) → ∀ x : (h.h q).obj (ofSpace Z : GTopPair G),
      x ∈ ⨆ j, (h.map q (ofMap (inclMap (Y j)))).range := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Z _ _ _ Y _ hs _ x
    have := h.subsingleton_of_sub_eq_top (ofSpace Z : GTopPair G)
      (fun z => by obtain ⟨j, hj, -⟩ := hs z; exact absurd hj (Finset.notMem_empty j)) q
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  | insert i s hi ih =>
    intro Z _ _ _ Y hY hs hd x
    let C : SubMulAction G Z := ⟨(Y i : Set Z)ᶜ, fun g z hz h => hz (by
      simpa using (Y i).smul_mem g⁻¹ h)⟩
    obtain ⟨a, b, rfl⟩ := h.exists_add_of_isClopen q C (Y i) (hY i).compl
      (fun z => not_not.symm) x
    refine add_mem ?_ (AddSubgroup.mem_iSup_of_mem i ⟨b, rfl⟩)
    have h1 := ih (Z := C) (fun j => preimageSub (inclMap C) (Y j))
      (fun j => (hY j).preimage continuous_subtype_val) (fun z => by
        obtain ⟨j, hj, hz⟩ := hs z.1
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd hz z.2
        · exact ⟨j, hj, hz⟩) (fun i j z hi hj => hd i j z.1 hi hj) a
    have h2 : (⨆ j, (h.map q (ofMap (inclMap (preimageSub (inclMap C) (Y j))))).range) ≤
        (⨆ j, (h.map q (ofMap (inclMap (Y j)))).range).comap (h.map q (ofMap (inclMap C))) := by
      refine iSup_le fun j => ?_
      rintro _ ⟨y, rfl⟩
      refine AddSubgroup.mem_iSup_of_mem j ⟨h.map q (ofMap (X := preimageSub (inclMap C) (Y j))
        (Y := Y j) ⟨⟨fun z => ⟨z.1.1, z.2⟩, (continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk _⟩, fun _ _ => rfl⟩) y, ?_⟩
      rw [h.map_map, h.map_map]
      rfl
    exact h2 h1

variable {J : Type u} (X : J → Type u) [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)]
  [∀ j, ContinuousSMul G (X j)]

open scoped Classical in
/-- The inclusions of the summands induce an isomorphism `⨁_j h_q(X_j) ≅ h_q(⨿_j X_j)`. -/
def HasSum : Prop :=
  Bijective (DirectSum.toAddMonoid (β := fun j => (h.h q).obj (ofSpace (X j)))
    fun j => h.map q (sigmaIncl X j))

variable {h q X}

theorem HasSum.mem_iSup_range (H : h.HasSum q X) (x : (h.h q).obj (sigmaSpace X)) :
    x ∈ ⨆ j, (h.map q (sigmaIncl X j)).range := by
  classical
  obtain ⟨z, rfl⟩ := H.2 x
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of j y => rw [DirectSum.toAddMonoid_of]; exact AddSubgroup.mem_iSup_of_mem j ⟨y, rfl⟩
  | add y z hy hz => rw [map_add]; exact add_mem hy hz

theorem HasSum.exists_hom (H : h.HasSum q X) {B : Type*} [AddCommGroup B]
    (T : ∀ j, (h.h q).obj (ofSpace (X j)) →+ B) :
    ∃ t : (h.h q).obj (sigmaSpace X) →+ B, ∀ j y, t (h.map q (sigmaIncl X j) y) = T j y := by
  classical
  let e := AddEquiv.ofBijective _ H
  refine ⟨(DirectSum.toAddMonoid T).comp e.symm.toAddMonoidHom, fun j y => ?_⟩
  have h1 : e.symm (h.map q (sigmaIncl X j) y) = DirectSum.of _ j y :=
    e.symm_apply_eq.2 (DirectSum.toAddMonoid_of
      (β := fun j => (h.h q).obj (ofSpace (X j))) (fun j => h.map q (sigmaIncl X j)) j y).symm
  exact (congrArg (DirectSum.toAddMonoid T) h1).trans (DirectSum.toAddMonoid_of _ _ _)

theorem IsAdditive.hasSum (hh : h.IsAdditive) : h.HasSum q X :=
  hh q J X

variable (h q X)

/-- **Finite disjoint unions**: every equivariant homology theory takes finite disjoint unions to
direct sums. -/
theorem hasSum_of_finite [Finite J] : h.HasSum q X := by
  classical
  have := Fintype.ofFinite J
  let Y : J → SubMulAction G (Σ j, X j) := fun j => ⟨{z | z.1 = j}, fun _ _ hz => hz⟩
  have hY : ∀ j, IsClopen (Y j : Set (Σ j, X j)) := fun j =>
    ⟨isClosed_sigma_iff.2 fun i => isClosed_const (p := i = j),
      isOpen_sigma_iff.2 fun i => isOpen_const (p := i = j)⟩
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => DFinsupp.ext fun i => ?_
    let C : SubMulAction G (Σ j, X j) := ⟨{z | z.1 ≠ i}, fun _ _ hz => hz⟩
    let P : GTopPair G := ⟨Σ j, X j, C⟩
    -- the projection to `h_q(X, X ∖ X_i)`
    have h1 : ∀ j ≠ i, ∀ y, h.map q (toPair P) (h.map q (sigmaIncl X j) y) = 0 := by
      intro j hj y
      let a : (ofSpace (X j) : GTopPair G) ⟶ ofSpace C :=
        ofMap ⟨⟨fun x => ⟨⟨j, x⟩, hj⟩, continuous_sigmaMk.subtype_mk _⟩, fun _ _ => rfl⟩
      have h2 : h.map q (sigmaIncl X j) y = h.map q (fromSub P) (h.map q a y) :=
        (h.map_map q a (fromSub P) y).symm
      rw [h2]
      exact (h.exact_map_map q P _).2 ⟨_, rfl⟩
    have h2 : Bijective fun y => h.map q (toPair P) (h.map q (sigmaIncl X i) y) := by
      have h3 : closure (Y i : Set (Σ j, X j))ᶜ ⊆ interior P.sub := by
        have h4 : (Y i : Set (Σ j, X j))ᶜ = P.sub := rfl
        rw [← h4, (hY i).compl.1.closure_eq, (hY i).compl.2.interior_eq]
      let e : (ofSpace (X i) : GTopPair G) ⟶ within (Y i) C :=
        ⟨⟨⟨fun x => ⟨⟨i, x⟩, rfl⟩, (continuous_sigmaMk (σ := X) (i := i)).subtype_mk _⟩,
          fun _ _ => rfl⟩, fun _ h => h.elim⟩
      have hemb : Topology.IsEmbedding (Sigma.mk i : X i → Σ j, X j) :=
        Topology.IsEmbedding.sigmaMk
      have hb : Bijective (fun x : X i => (⟨⟨i, x⟩, rfl⟩ : Y i)) := by
        refine ⟨fun x y hxy => hemb.injective (congrArg Subtype.val hxy), ?_⟩
        rintro ⟨⟨j, x⟩, hj⟩
        obtain rfl : j = i := hj
        exact ⟨x, rfl⟩
      let e' : X i ≃ₜ Y i := (Equiv.ofBijective _ hb).toHomeomorphOfIsInducing
        (Topology.IsInducing.subtypeVal.of_comp_iff.1 hemb.isInducing)
      have he : Bijective (h.map q e) := by
        refine h.bijective_map_of_inverse q e ⟨⟨⟨e'.symm, e'.symm.continuous⟩, fun g y => ?_⟩,
          fun y hy => (hy y.2).elim⟩ (fun x => e'.symm_apply_apply x)
          fun y => e'.apply_symm_apply y
        refine e'.injective ((e'.apply_symm_apply _).trans ?_)
        exact (congrArg (g • ·) (e'.apply_symm_apply y)).symm
      have h5 := (h.excision q P (Y i) h3).comp he
      have h6 : h.map q (withinToPair (Y i) P.sub) ∘ h.map q e =
          fun y => h.map q (toPair P) (h.map q (sigmaIncl X i) y) := funext fun y =>
        (h.map_map q _ _ y).trans (h.map_map q (sigmaIncl X i) (toPair P) y).symm
      exact h6 ▸ h5
    refine h2.1 (Eq.trans ?_ (map_zero ((h.map q (toPair P)).comp
      (h.map q (sigmaIncl X i)))).symm)
    have h7 := congrArg (h.map q (toPair P)) hz
    rw [map_zero, ← DirectSum.sum_univ_of z, map_sum, map_sum] at h7
    rw [← h7, Finset.sum_eq_single i]
    · rw [DirectSum.toAddMonoid_of]
    · intro j _ hj
      rw [DirectSum.toAddMonoid_of]
      exact h1 j hj _
    · exact fun hi => absurd (Finset.mem_univ i) hi
  · intro x
    have h1 := h.mem_iSup_range_of_finset q Finset.univ Y hY
      (fun z => ⟨z.1, Finset.mem_univ _, rfl⟩) (fun i j z hi hj => hi.symm.trans hj) x
    refine (iSup_le (a := (DirectSum.toAddMonoid (β := fun j => (h.h q).obj (ofSpace (X j)))
      fun j => h.map q (sigmaIncl X j)).range) fun j => ?_) h1
    rintro _ ⟨y, rfl⟩
    have hs : ∀ z : Y j, ∃ x : X j, (⟨j, x⟩ : Σ j, X j) = z.1 := by
      rintro ⟨⟨k, x⟩, hk⟩
      obtain rfl : k = j := hk
      exact ⟨x, rfl⟩
    choose r hr using hs
    have hrc : Continuous r := by
      refine (Topology.IsEmbedding.sigmaMk (σ := X) (i := j)).isInducing.continuous_iff.2 ?_
      have : Sigma.mk j ∘ r = (Subtype.val : Y j → Σ j, X j) := funext hr
      rw [this]
      exact continuous_subtype_val
    let ρ : (ofSpace (Y j) : GTopPair G) ⟶ ofSpace (X j) := ofMap ⟨⟨r, hrc⟩, fun g z => by
      refine (Topology.IsEmbedding.sigmaMk (σ := X) (i := j)).injective ?_
      exact (hr (g • z)).trans (congrArg (g • ·) (hr z)).symm⟩
    refine ⟨DirectSum.of _ j (h.map q ρ y), ?_⟩
    rw [DirectSum.toAddMonoid_of, h.map_map]
    exact congrArg (fun f => h.map q f y) (GTopPair.hom_ext fun z => hr z)

end GHomologyTheory

end TopComb
