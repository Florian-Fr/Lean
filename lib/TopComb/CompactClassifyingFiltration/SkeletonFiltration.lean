module

public import TopComb.CompactClassifyingFiltration.HaloFiltration
public import TopComb.EquivariantHomotopy.FamilyHomology.Models
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.Colimit
public import TopComb.GCW.Subcomplex
public import TopComb.Mackey.OrdinaryTheoryLie.ComplexPairs

/-!
# The skeleton filtration in an equivariant homology theory

Let `(X, A)` be a relative `G`-complex for the topological group `G`, with skeleta `X_{<n}`, and
`h` an equivariant homology theory. No restriction is made on the dimension or on the number of
cells.

* `RelGCWComplex.layerEquiv`: **the first page.** If the `n`-cells are `G/K_j × Dⁿ`, `j ∈ J_n`, then
  `h_q(X_{<n+1}, X_{<n}) ≅ ⨁_j h_{q-n}(G/K_j)`.
* `RelGCWComplex.isHaloFiltration_skel`: the skeleta form a halo filtration. Hence for additive `h`
  the group `h_q(X, A)` is the direct limit of the groups `h_q(X_{<n}, A)`
  (`RelGCWComplex.exists_map_skel_eq`, `RelGCWComplex.exists_map_skel_eq_zero`).
* `RelGCWComplex.subsingleton_of_orbits`: **vanishing.** If `h` is additive and
  `h_{q-n}(G/K_j) = 0` for every `n` and every `n`-cell `G/K_j × Dⁿ`, then `h_q(X, A) = 0`.
* `RelGCWComplex.isIsoOn_of_orbits`: **comparison.** A natural transformation of additive theories
  which is an isomorphism on the orbits `G/K_j` of the cells is an isomorphism on `(X, A)`.

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), uses the filtration of the classifying
space `EW` in this way in II (8.2) and IV (10.3).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

open GTopPair

universe v u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Triples of subspaces -/

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G) {Z : Type u} [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] {A B C : SubMulAction G Z}

/-- The exact sequence `h_q(B, A) → h_q(Z, A) → h_q(Z, B) → h_{q-1}(B, A)` of a triple. -/
def tripleSeq (hAB : A ≤ B) : LongExactSeq.{v} where
  A q := (h.h q).obj (within B A)
  X q := (h.h q).obj (⟨Z, A⟩ : GTopPair G)
  P q := (h.h q).obj (⟨Z, B⟩ : GTopPair G)
  i q := h.map q (withinToPair B A)
  j q := h.map q (changeSub hAB)
  d q := h.tripleδ A B q
  exact_A q := h.exact_tripleδ_incl hAB q
  exact_X q := h.exact_incl_proj hAB q
  exact_P q := h.exact_proj_tripleδ hAB q

/-- The pair `(B, A)`, formed within the subspace `C` of `Z`. -/
theorem bijective_map_nested (hBC : B ≤ C) (q : ℤ) :
    Bijective (h.map q (withinMap (inclMap C) (S := preimageSub (inclMap C) B)
      (B := preimageSub (inclMap C) A) (S' := B) (B' := A) (fun _ hz => hz) fun _ _ hz => hz)) :=
  h.bijective_map_of_inverse q _ (⟨⟨⟨fun x => ⟨⟨x.1, hBC x.2⟩, x.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ _ => rfl⟩, fun _ hx => hx⟩ :
      within B A ⟶ within (preimageSub (inclMap C) B) (preimageSub (inclMap C) A))
    (fun _ => rfl) fun _ => rfl

/-- For `A ⊆ B ⊆ C`: if `h_q(B, A) = 0` and `h_q(C, B) = 0`, then `h_q(C, A) = 0`. -/
theorem subsingleton_within_trans (hAB : A ≤ B) (hBC : B ≤ C) {q : ℤ}
    (h₁ : Subsingleton ((h.h q).obj (within B A))) (h₂ : Subsingleton ((h.h q).obj (within C B))) :
    Subsingleton ((h.h q).obj (within C A)) := by
  have hAB' : preimageSub (inclMap C) A ≤ preimageSub (inclMap C) B := fun _ hx => hAB hx
  have h3 := (h.bijective_map_nested (A := A) hBC q).1.subsingleton
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨z, rfl⟩ := (h.exact_incl_proj hAB' q y).1 (Subsingleton.elim (α := (h.h q).obj
    (within C B)) _ _)
  rw [Subsingleton.elim z 0, map_zero]

end GHomologyTheory

namespace GHomologyTheory.Hom

variable {h k : GHomologyTheory.{v} G} (t : Hom h k)

variable {t}

/-- For `A ⊆ B ⊆ Z`: a transformation which is an isomorphism on `(B, A)` and on `(Z, B)` is one on
`(Z, A)`. -/
theorem isIsoOn_triple {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    {A B : SubMulAction G Z} (hAB : A ≤ B) (h₁ : t.IsIsoOn (within B A))
    (h₂ : t.IsIsoOn (⟨Z, B⟩ : GTopPair G)) : t.IsIsoOn (⟨Z, A⟩ : GTopPair G) :=
  ({ a := fun q => ((t.app q).app (within B A)).hom
     x := fun q => ((t.app q).app (⟨Z, A⟩ : GTopPair G)).hom
     p := fun q => ((t.app q).app (⟨Z, B⟩ : GTopPair G)).hom
     comm_i := fun q z => t.naturality_apply q _ z
     comm_j := fun q z => t.naturality_apply q _ z
     comm_d := fun q z => t.app_tripleδ A B q z } :
    LongExactSeq.Hom (h.tripleSeq hAB) (k.tripleSeq hAB)).bijective_X h₁ h₂

/-- A transformation which is an isomorphism on `Q` is one on every pair isomorphic to `Q`. -/
theorem IsIsoOn.of_iso {P Q : GTopPair G} (hQ : t.IsIsoOn Q) (e : P ≅ Q) : t.IsIsoOn P :=
  hQ.of_retract e.hom e.inv (by rw [e.hom_inv_id]; exact .refl _)

/-- For `A ⊆ B ⊆ C`: a transformation which is an isomorphism on `(B, A)` and on `(C, B)` is one on
`(C, A)`. -/
theorem isIsoOn_within_trans {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    {A B C : SubMulAction G Z} (hAB : A ≤ B) (hBC : B ≤ C) (h₁ : t.IsIsoOn (within B A))
    (h₂ : t.IsIsoOn (within C B)) : t.IsIsoOn (within C A) := by
  refine isIsoOn_triple (A := preimageSub (inclMap C) A) (B := preimageSub (inclMap C) B)
    (fun _ hx => hAB hx) (h₁.of_iso ?_) h₂
  exact
    { hom := withinMap (inclMap C) (fun _ hz => hz) fun _ _ hz => hz
      inv := ⟨⟨⟨fun x => ⟨⟨x.1, hBC x.2⟩, x.2⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ _ => rfl⟩, fun _ hx => hx⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- A transformation which is an isomorphism on `(X, A)` is one on its suspension
`I × (X, A)` relative to `∂I × X ∪ I × A`. -/
theorem IsIsoOn.suspend {P : GTopPair G} (hP : t.IsIsoOn P) : t.IsIsoOn (suspend P) := by
  intro q
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  have h1 : Bijective ((t.app q).app (within (GTopPair.suspend P).sub P.upperSub)) := by
    have h2 : (t.app q).app (within (GTopPair.suspend P).sub P.upperSub) ∘ h.map q (lowerEnd P) =
        k.map q (lowerEnd P) ∘ (t.app q).app P := funext fun z => t.naturality_apply q _ z
    rw [← Bijective.of_comp_iff _ (h.bijective_map_lowerEnd P q), h2]
    exact (k.bijective_map_lowerEnd P q).comp (hP q)
  have h3 : k.tripleδ P.upperSub (GTopPair.suspend P).sub q ∘
      (t.app (q + 1)).app (GTopPair.suspend P) = (t.app q).app
        (within (GTopPair.suspend P).sub P.upperSub) ∘
          h.tripleδ P.upperSub (GTopPair.suspend P).sub q :=
    funext fun z => (t.app_tripleδ P.upperSub (GTopPair.suspend P).sub q z).symm
  rw [← Bijective.of_comp_iff' (k.bijective_tripleδ_suspend P q), h3]
  exact h1.comp (h.bijective_tripleδ_suspend P q)

/-- A transformation which is an isomorphism on the `G`-space `Y` is one on
`(Dⁿ, S^{n-1}) × Y`. -/
theorem IsIsoOn.diskPair {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (hY : t.IsIsoOn (ofSpace Y)) (n : ℕ) : t.IsIsoOn (diskPair n Y) := by
  induction n with
  | zero => exact hY.of_iso (diskPairZeroIso Y).symm
  | succ n ih => exact ih.suspend.of_iso (diskPairSuccIso n Y)

end GHomologyTheory.Hom

/-! ### Disks -/

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G)

/-- The groups of a theory in equal degrees. -/
def degreeCongr (P : GTopPair G) {q r : ℤ} (e : q = r) : (h.h q).obj P ≃+ (h.h r).obj P :=
  e ▸ AddEquiv.refl _

/-- **Suspension.** `h_q((Dⁿ, S^{n-1}) × Y) ≅ h_{q-n}(Y)`. -/
def diskPairEquiv (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ∀ (n : ℕ) (q : ℤ), (h.h q).obj (diskPair n Y : GTopPair G) ≃+
      (h.h (q - n)).obj (ofSpace Y : GTopPair G)
  | 0, q => (AddEquiv.ofBijective _ (h.bijective_map_iso q (diskPairZeroIso Y))).symm.trans
      (h.degreeCongr _ (sub_zero q).symm)
  | n + 1, q => (h.degreeCongr _ (sub_add_cancel q 1).symm).trans <|
      (AddEquiv.ofBijective _ (h.bijective_map_iso (q - 1 + 1) (diskPairSuccIso n Y))).trans <|
        (h.suspension (diskPair n Y) (q - 1)).trans <| (diskPairEquiv Y n (q - 1)).trans <|
          h.degreeCongr _ (by push_cast; ring)

end GHomologyTheory

/-! ### The skeleton filtration -/

namespace RelGCWComplex

variable {P : GTopPair G}
  (K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier))

/-- The skeleta of a relative `G`-complex form a halo filtration. -/
theorem isHaloFiltration_skel : IsHaloFiltration K.skel where
  mono _ _ hmn := K.skel_mono hmn
  halo n := (K.relSkeletonLT n).isGCofibration.isGHaloRetract
  exhaust x := mem_iUnion.1 (K.iUnion_skeletonLT.symm ▸ mem_univ x)
  continuous_of _ hf := continuousOn_univ.1 (K.continuousOn_of_skeletonLT hf)

variable {h k : GHomologyTheory.{v} G}

/-- Every element of `h_q(X, A)` comes from some `h_q(X_{<n}, A)`, if `h` is additive. -/
theorem exists_map_skel_eq (hh : h.IsAdditive) (q : ℤ) (y : (h.h q).obj P) :
    ∃ n, ∃ z, h.map q (withinToPair (K.skel n) P.sub) z = y :=
  K.isHaloFiltration_skel.exists_map_eq K.sub_le_skel hh q y

/-- An element of `h_q(X_{<n}, A)` which vanishes in `h_q(X, A)` vanishes in some
`h_q(X_{<m}, A)`, if `h` is additive. -/
theorem exists_map_skel_eq_zero (hh : h.IsAdditive) (q : ℤ) {n : ℕ}
    {y : (h.h q).obj (within (K.skel n) P.sub)}
    (hy : h.map q (withinToPair (K.skel n) P.sub) y = 0) :
    ∃ m, ∃ hm : n ≤ m, h.map q (withinIncl (K.skel_mono hm) fun _ _ h => h :
      within (K.skel n) P.sub ⟶ within (K.skel m) P.sub) y = 0 :=
  K.isHaloFiltration_skel.exists_map_eq_zero K.sub_le_skel hh q hy

/-- `h_q(X_{<0}, A) = 0`. -/
theorem subsingleton_skel_zero (q : ℤ) :
    Subsingleton ((h.h q).obj (within (K.skel 0) P.sub)) :=
  h.subsingleton_of_sub_eq_top (within (K.skel 0) P.sub)
    (fun x : K.skel 0 => K.skeletonLT_zero.subset x.2) q

/-- If `h` is additive and `h_q(X_{<n+1}, X_{<n}) = 0` for every `n`, then `h_q(X, A) = 0`. -/
theorem subsingleton_of_layers (hh : h.IsAdditive) {q : ℤ}
    (hl : ∀ n, Subsingleton ((h.h q).obj (K.layer n))) : Subsingleton ((h.h q).obj P) := by
  have key : ∀ n, Subsingleton ((h.h q).obj (within (K.skel n) P.sub)) := by
    intro n
    induction n with
    | zero => exact K.subsingleton_skel_zero q
    | succ n ih =>
      exact h.subsingleton_within_trans (K.sub_le_skel n) (K.skel_mono n.le_succ) ih (hl n)
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨n, z, rfl⟩ := K.exists_map_skel_eq hh q y
  have := key n
  rw [Subsingleton.elim z 0, map_zero]

/-- A natural transformation of additive theories which is an isomorphism on the pairs
`(X_{<n+1}, X_{<n})` is an isomorphism on `(X, A)`. -/
theorem isIsoOn_of_layers (hh : h.IsAdditive) (hk : k.IsAdditive) {t : GHomologyTheory.Hom h k}
    (hl : ∀ n, t.IsIsoOn (K.layer n)) : t.IsIsoOn P := by
  have key : ∀ n, t.IsIsoOn (within (K.skel n) P.sub) := by
    intro n
    induction n with
    | zero =>
      intro q
      have h1 := K.subsingleton_skel_zero (h := h) q
      have h2 := K.subsingleton_skel_zero (h := k) q
      exact ⟨injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    | succ n ih =>
      exact GHomologyTheory.Hom.isIsoOn_within_trans (K.sub_le_skel n) (K.skel_mono n.le_succ) ih
        (hl n)
  intro q
  constructor
  · refine (injective_iff_map_eq_zero ((t.app q).app P).hom).2 fun x hx => ?_
    obtain ⟨n, z, rfl⟩ := K.exists_map_skel_eq hh q x
    have h1 : k.map q (withinToPair (K.skel n) P.sub)
        ((t.app q).app (within (K.skel n) P.sub) z) = 0 :=
      (t.naturality_apply q _ z).symm.trans hx
    obtain ⟨m, hm, h2⟩ := K.exists_map_skel_eq_zero hk q h1
    have h3 : h.map q (withinIncl (K.skel_mono hm) fun _ _ h => h :
        within (K.skel n) P.sub ⟶ within (K.skel m) P.sub) z = 0 := by
      refine (key m q).1 ((t.naturality_apply q _ z).trans (Eq.trans h2 ?_))
      exact (map_zero ((t.app q).app (within (K.skel m) P.sub)).hom).symm
    have h4 := congrArg (h.map q (withinToPair (K.skel m) P.sub)) h3
    rw [h.map_map, map_zero] at h4
    exact h4
  · intro y
    obtain ⟨n, z, rfl⟩ := K.exists_map_skel_eq hk q y
    obtain ⟨z, rfl⟩ := (key n q).2 z
    exact ⟨h.map q (withinToPair (K.skel n) P.sub) z, t.naturality_apply q _ z⟩

variable [IsTopologicalGroup G]

/-- **The first page of the skeleton filtration.** If the `n`-cells of `(X, A)` are `G/K_j × Dⁿ`,
then `h_q(X_{<n+1}, X_{<n}) ≅ ⨁_j h_{q-n}(G/K_j)`. The theory `h` has to be additive for the family
of the orbits of the `n`-cells; this holds for every theory if there are finitely many. -/
def layerEquiv (h : GHomologyTheory.{v} G) (n : ℕ) (q : ℤ)
    (hs : h.HasSum (q - n) fun j => G ⧸ K.isotropy n j) :
    (h.h q).obj (K.layer n) ≃+
      DirectSum (K.cell n) fun j => (h.h (q - n)).obj (ofSpace (G ⧸ K.isotropy n j)) := by
  classical
  exact (AddEquiv.ofBijective _ ((K.layerCells n).bijective_map_orbitDiskMap
    (K.isClosed_layer_sub n) h q)).symm.trans <| (h.diskPairEquiv _ n q).trans
      (AddEquiv.ofBijective _ hs).symm

/-- If `h` is additive and `h_{q-n}(G/K_j) = 0` for every `n`-cell `G/K_j × Dⁿ`, then
`h_q(X_{<n+1}, X_{<n}) = 0`. -/
theorem subsingleton_layer_of_orbits (hh : h.IsAdditive) {n : ℕ} {q : ℤ}
    (ho : ∀ j, Subsingleton ((h.h (q - n)).obj (ofSpace (G ⧸ K.isotropy n j)))) :
    Subsingleton ((h.h q).obj (K.layer n)) :=
  have : Subsingleton (DirectSum (K.cell n) fun j =>
    (h.h (q - n)).obj (ofSpace (G ⧸ K.isotropy n j))) :=
      ⟨fun _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _⟩
  (K.layerEquiv h n q hh.hasSum).injective.subsingleton

/-- **Vanishing.** Let `h` be additive and `h_{q-n}(G/K_j) = 0` for every `n` and every `n`-cell
`G/K_j × Dⁿ` of the relative `G`-complex `(X, A)`. Then `h_q(X, A) = 0`. -/
theorem subsingleton_of_orbits (hh : h.IsAdditive) {q : ℤ}
    (ho : ∀ (n : ℕ) j, Subsingleton ((h.h (q - n)).obj (ofSpace (G ⧸ K.isotropy n j)))) :
    Subsingleton ((h.h q).obj P) :=
  K.subsingleton_of_layers hh fun n => K.subsingleton_layer_of_orbits hh (ho n)

/-- **Comparison.** A natural transformation of additive theories which is an isomorphism on the
orbits `G/K_j` of the cells of the relative `G`-complex `(X, A)` is an isomorphism on `(X, A)`. -/
theorem isIsoOn_of_orbits (hh : h.IsAdditive) (hk : k.IsAdditive) {t : GHomologyTheory.Hom h k}
    (ho : ∀ n j, t.IsIsoOn (ofSpace (G ⧸ K.isotropy n j))) : t.IsIsoOn P := by
  refine K.isIsoOn_of_layers hh hk fun n q => ?_
  let c := K.layerCells n
  have h1 : t.IsIsoOn (diskPair n (OrbitSum c.orbits)) :=
    (GHomologyTheory.Hom.isIsoOn_sigma hh hk (fun j => G ⧸ (c.orbits j).sub) (ho n)).diskPair n
  have h2 : (t.app q).app (K.layer n) ∘ h.map q c.orbitDiskMap =
      k.map q c.orbitDiskMap ∘ (t.app q).app (diskPair n (OrbitSum c.orbits)) :=
    funext fun z => t.naturality_apply q _ z
  rw [← Bijective.of_comp_iff _ (c.bijective_map_orbitDiskMap (K.isClosed_layer_sub n) h q), h2]
  exact (c.bijective_map_orbitDiskMap (K.isClosed_layer_sub n) k q).comp (h1 q)

end RelGCWComplex

end TopComb
