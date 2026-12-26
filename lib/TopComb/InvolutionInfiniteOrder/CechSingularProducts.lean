module

public import TopComb.InvolutionInfiniteOrder.TotalCochains

@[expose] public section

/-!
# The comparison of Čech and singular cohomology and cup products

Let `X` be a space and `R` a commutative ring. The comparison map `Ȟⁿ(X; R) → Hⁿ(X; R)` from Čech to
singular cohomology respects cup products of classes of positive degree
(`Cech.cechToSingular_cup`).

The comparison map of an open covering `U` is defined by the total complex of the Čech double
complex of singular chains, which maps to the chains of the nerve and to the singular chains of `X`.
A function `c` of tuples of indices and a singular cochain `s` of the same degree are compared by a
family of functions `Θ` if the total coboundary of `Θ` is the difference of the two cochains
(`Cech.Compares`); for cocycles this means that the comparison map sends the class of `c` to the
class of `s` (`Cech.familyComparison_eq_iff`). If `Θ` compares `c` and `s`, and `Θ'` compares `d`
and `t`, then `± Θ ∪ d ± s ∪ Θ'` compares `c ∪ d` and `s ∪ t` (`Cech.Compares.product`).
-/

noncomputable section

open CategoryTheory Limits Opposite Finset TopologicalSpace AbstractSimplicialComplex
open TopComb.NerveMaps TopComb.TopObstruction TopComb.Smith TopComb.AlexanderSpanier
open TopComb.DoubleLeibniz
open scoped Simplicial

namespace TopComb.Cech

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] {U : ι → Opens X} {R : Type} [CommRing R]
  {k l : ℕ}

/-! ### Sequences -/

/-- The coboundary of a function of tuples, on sequences and on tuples. -/
theorem seqCob_eq_coboundary {W : Type} {r : ℕ} (e : (Fin (r + 1) → W) → R) (w : ℕ → W) :
    CechBorel.seqCob R e w = coboundary e (seqSeg (r + 1) w) := by
  rw [CechBorel.seqCob, coboundary, ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : R) ^ j • e (seqSeg r (seqDel j w)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [seqSeg_comp_succAbove, neg_one_pow_zsmul R]

/-- The vertices of the simplex as a sequence. -/
abbrev vertexSeq (q : ℕ) : ℕ → Fin (q + 1) := seqExt id

/-- The functions of the faces of a map `σ` of a simplex. -/
def onFaces (Θ : ValueFamily X ι R) {N : ℕ} (σ : C(ObSimplex N, X)) : Family ι (Fin N) R :=
  fun p q a b => Θ p q a (σ.comp (simplexMap b))

omit [LinearOrder ι] in
theorem valueCob_eq_tcob (Θ : ValueFamily X ι R) {N : ℕ} (σ : C(ObSimplex N, X)) (p q : ℕ)
    (α : ℕ → ι) (β : ℕ → Fin N) :
    valueCob Θ p q (seqSeg p α) (σ.comp (simplexMap (seqSeg q β))) =
      tcob (onFaces Θ σ) p q α β := by
  refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
  · rcases p with _ | p
    · rfl
    · exact (seqCob_eq_coboundary (fun a => Θ p q a (σ.comp (simplexMap (seqSeg q β)))) α).symm
  · rcases q with _ | q
    · rfl
    · refine Eq.trans ?_ (seqCob_eq_coboundary (fun b => Θ p q (seqSeg p α)
        (σ.comp (simplexMap b))) β).symm
      refine Finset.sum_congr rfl fun j _ => congrArg _ (congrArg (Θ p q (seqSeg p α)) ?_)
      rw [ContinuousMap.comp_assoc, simplexMap_comp]

/-- **Comparison of a function of tuples of indices and a singular cochain** of the same degree `k`
by the family `Θ`: on the small pairs the total coboundary of `Θ` is `c` in the bidegree `(k, 0)`,
`-s` in the bidegree `(0, k)` and zero in the others. -/
def Compares (U : ι → Opens X) (Θ : ValueFamily X ι R) (c : (Fin (k + 1) → ι) → R)
    (s : C(ObSimplex (k + 1), X) → R) : Prop :=
  ∀ p q, p + q = k → ∀ (α : ℕ → ι) (σ : C(ObSimplex (q + 1), X)), IsSmall U (seqSeg p α) σ →
    valueCob Θ p q (seqSeg p α) σ = diff c (onTuples s σ) p q α (vertexSeq q)

theorem seqSeg_comp_vertexSeq {W : Type} {i q : ℕ} (β : ℕ → W) (hi : i ≤ q) :
    seqSeg q β ∘ seqSeg i (vertexSeq q) = seqSeg i β := by
  funext j
  have h : vertexSeq q j = ⟨j, by omega⟩ := seqExt_apply_of_le _ (by omega)
  change seqSeg q β (vertexSeq q j) = _
  rw [h]
  rfl

omit [LinearOrder ι] in
/-- Small pairs and faces. -/
theorem IsSmall.face [LinearOrder ι] {p q p' q' : ℕ} {α α' : ℕ → ι} {σ : C(ObSimplex (q + 1), X)}
    (h : IsSmall U (seqSeg p α) σ) {e : ℕ → ℕ} (he : StrictMono e) (hp : e p' ≤ p)
    (hα : ∀ i, α' i = α (e i)) (b : Fin (q' + 1) → Fin (q + 1)) :
    IsSmall U (seqSeg p' α') (σ.comp (simplexMap b)) := by
  have h1 : ∀ i : Fin (p' + 1), e i ≤ p := fun i =>
    (he.monotone (by omega : (i : ℕ) ≤ p')).trans hp
  have h2 : ∀ i : Fin (p' + 1), seqSeg p' α' i = seqSeg p α ⟨e i, by have := h1 i; omega⟩ :=
    fun i => hα i
  refine ⟨fun i j hij => ?_, fun i t => ?_⟩
  · rw [h2, h2]
    exact h.1 (he hij)
  · rw [h2]
    exact h.2 _ _

theorem Compares.congr {Θ : ValueFamily X ι R} {c c' : (Fin (k + 1) → ι) → R}
    {s : C(ObSimplex (k + 1), X) → R} (H : Compares U Θ c s)
    (h : ∀ (a : Fin (k + 1) → ι) (σ : C(ObSimplex 1, X)), IsSmall U a σ → c a = c' a) :
    Compares U Θ c' s := fun p q hpq α σ hσ => (H p q hpq α σ hσ).trans <| by
  rw [diff, diff]
  refine congrArg (· - _) ?_
  split_ifs with hp
  · obtain ⟨rfl, rfl⟩ := hp
    exact h _ _ hσ
  · rfl

/-- The comparison on the faces of a map of a simplex. -/
theorem Compares.tcob_eq {Θ : ValueFamily X ι R} {c : (Fin (k + 1) → ι) → R}
    {s : C(ObSimplex (k + 1), X) → R} (H : Compares U Θ c s) {p q N : ℕ} (h : p + q = k)
    {α : ℕ → ι} {β : ℕ → Fin N} {σ : C(ObSimplex N, X)}
    (hs : IsSmall U (seqSeg p α) (σ.comp (simplexMap (seqSeg q β)))) :
    tcob (onFaces Θ σ) p q α β = diff c (onTuples s σ) p q α β := by
  rw [← valueCob_eq_tcob, H p q h α _ hs, diff, diff]
  congr 1
  split_ifs with h1
  · obtain ⟨-, rfl⟩ := h1
    rw [onTuples_comp, seqSeg_comp_vertexSeq _ le_rfl]
  · rfl

/-- The family that compares products. -/
def productFamily (Θ Θ' : ValueFamily X ι R) (d : (Fin (l + 1) → ι) → R)
    (s : C(ObSimplex (k + 1), X) → R) : ValueFamily X ι R :=
  fun p q a σ => product (onFaces Θ σ) (onFaces Θ' σ) d (onTuples s σ) p q a id

omit [LinearOrder ι] in
theorem onFaces_productFamily (Θ Θ' : ValueFamily X ι R) (d : (Fin (l + 1) → ι) → R)
    (s : C(ObSimplex (k + 1), X) → R) {N : ℕ} (σ : C(ObSimplex N, X)) :
    onFaces (productFamily Θ Θ' d s) σ =
      product (onFaces Θ σ) (onFaces Θ' σ) d (onTuples s σ) := by
  funext p q a b
  have h1 : ∀ {i : ℕ} (w : ℕ → Fin (q + 1)) (w' : ℕ → Fin N), (∀ j, b (w j) = w' j) →
      b ∘ seqSeg i w = seqSeg i w' := fun w w' h => funext fun j => h j
  simp only [onFaces, productFamily, product, mulRight, mulLeft, onTuples_comp,
    ContinuousMap.comp_assoc, simplexMap_comp, Function.comp_id]
  rfl

/-- **Products of comparisons.** -/
theorem Compares.product {Θ Θ' : ValueFamily X ι R} {c : (Fin (k + 1) → ι) → R}
    {s : C(ObSimplex (k + 1), X) → R} {d : (Fin (l + 1) → ι) → R}
    {t : C(ObSimplex (l + 1), X) → R} (H : Compares U Θ c s) (H' : Compares U Θ' d t)
    (hd : ∀ (a : Fin (l + 2) → ι) (σ : C(ObSimplex 1, X)), IsSmall U a σ → coboundary d a = 0)
    (hs : scob s = 0) :
    Compares U (productFamily Θ Θ' d s) (cupFun (n := k + l) rfl c d) (scup rfl s t) := by
  intro p q h α σ hσ
  have h0 : σ.comp (simplexMap (seqSeg q (vertexSeq q))) = σ := by
    rw [vertexSeq, seqSeg_seqExt, simplexMap_id, ContinuousMap.comp_id]
  have hsm {p' q' : ℕ} {α' : ℕ → ι} (i : ℕ) (hp : i + p' ≤ p) (hα : ∀ j, α' j = α (i + j))
      (b : Fin (q' + 1) → Fin (q + 1)) : IsSmall U (seqSeg p' α') (σ.comp (simplexMap b)) :=
    hσ.face (e := fun j => i + j) (fun _ _ hj => Nat.add_lt_add_left hj i) hp hα b
  have key := valueCob_eq_tcob (productFamily Θ Θ' d s) σ p q α (vertexSeq q)
  rw [h0] at key
  rw [key, onFaces_productFamily, product_spec (c := c) (t := onTuples t σ) h α (vertexSeq q)
    (fun i hi => ?_) (fun _ => ?_) (fun r hr => ?_) (fun r hr => ?_), diff]
  · refine congrArg₂ (· - ·) (if_congr (by omega) ?_ rfl) (if_congr (by omega) ?_ rfl)
    · rfl
    · rw [onTuples_scup]
      rfl
  · rw [seqCob_eq_coboundary]
    exact hd _ _ (hsm i (by omega) (fun _ => rfl) (fun _ => 0))
  · rw [seqCob_eq_coboundary, coboundary_onTuples, hs]
    rfl
  · exact H.tcob_eq (by omega) (hsm 0 (by omega) (fun _ => by rw [Nat.zero_add]) _)
  · exact H'.tcob_eq (by omega) (hsm 0 (by omega) (fun _ => by rw [Nat.zero_add]) _)

/-! ### Classes -/

theorem totalValues_sub {n p q : ℕ} (Φ Ψ : (coveringTotal U R).X n ⟶ ModuleCat.of R R)
    (h : p + q = n) {a : Fin (p + 1) → ι} {σ : C(ObSimplex (q + 1), X)} (hs : IsSmall U a σ) :
    totalValues (Φ - Ψ) p q a σ = totalValues Φ p q a σ - totalValues Ψ p q a σ := by
  obtain ⟨c, rfl, rfl⟩ := hs.exists_cell
  rw [totalValues_cell _ h, totalValues_cell _ h, totalValues_cell _ h, totalCellValue,
    Preadditive.comp_sub, Preadditive.comp_sub, Preadditive.comp_sub]
  rfl

/-- The functions of the difference of a cochain of the nerve and a singular cochain. -/
theorem totalValues_diff (φ : (familyChains U R).X k ⟶ ModuleCat.of R R)
    (s : C(ObSimplex (k + 1), X) → R) {p q : ℕ} (h : p + q = k) (α : ℕ → ι)
    {σ : C(ObSimplex (q + 1), X)} (hs : IsSmall U (seqSeg p α) σ) :
    totalValues ((familyAugmentation U R).f k ≫ φ -
      (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)).f k ≫ singularHom s) p q
        (seqSeg p α) σ = diff (nerveFun φ) (onTuples s σ) p q α (vertexSeq q) := by
  rw [totalValues_sub _ _ h hs, diff]
  refine congrArg₂ (· - ·) ?_ ?_
  · rcases q with _ | q
    · obtain rfl : p = k := h
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact totalValues_familyAugmentation_zero φ hs
    · rw [ite_eq_right (by omega)]
      exact totalValues_familyAugmentation_succ φ h hs
  · rcases p with _ | p
    · obtain rfl : q = k := by omega
      rw [ite_eq_left ⟨rfl, rfl⟩, vertexSeq, seqSeg_seqExt, onTuples_id]
      exact totalValues_cechTotalAugmentation_zero s hs
    · rw [ite_eq_right (by omega)]
      exact totalValues_cechTotalAugmentation_succ s h hs

/-- A cochain of the total complex bounds the difference if and only if a family of functions
compares the two cochains. -/
theorem exists_d_eq_iff (φ : (familyChains U R).X (k + 1) ⟶ ModuleCat.of R R)
    (s : C(ObSimplex (k + 2), X) → R) :
    (∃ Φ : (coveringTotal U R).X k ⟶ ModuleCat.of R R, (coveringTotal U R).d (k + 1) k ≫ Φ =
      (familyAugmentation U R).f (k + 1) ≫ φ -
        (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)).f (k + 1) ≫ singularHom s) ↔
      ∃ Θ, Compares U Θ (nerveFun φ) s := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨totalValues Φ, fun p q h α σ hs => ?_⟩
    rw [← totalValues_d Φ h hs, hΦ]
    exact totalValues_diff φ s h α hs
  · rintro ⟨Θ, H⟩
    refine ⟨ofValues Θ k, total_hom_ext fun p q h c => ?_⟩
    have e : seqSeg p (seqExt c.tuple) = c.tuple := seqSeg_seqExt _
    have hs : IsSmall U (seqSeg p (seqExt c.tuple)) c.simplex := e.symm ▸ c.isSmall
    rw [← totalValues_cell _ h, ← totalValues_cell _ h, ← e, totalValues_diff φ s h _ hs,
      ← H p q h _ _ hs, totalValues_d _ h hs]
    refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
    · rcases p with _ | p
      · rfl
      · refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
        exact totalValues_ofValues Θ (by omega) ⟨hs.1.comp j.strictMono_succAbove,
          fun i t => hs.2 _ t⟩
    · rcases q with _ | q
      · rfl
      · refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
        exact totalValues_ofValues Θ (by omega) ⟨hs.1, fun i t => hs.2 i _⟩

/-- **The comparison map of a family in terms of functions**: it sends the class of the cocycle `φ`
to the class of the singular cocycle `s` if and only if a family of functions compares them. -/
theorem familyComparison_eq_iff (hU : ⋃ i, (U i : Set X) = Set.univ)
    (z : (relCochainComplex (familyNerve U) ⊥ R (ModuleCat.of R R)).cycles (k + 1))
    {s : C(ObSimplex (k + 2), X) → R} {x : TopComb.CohomologyGroup R (TopCat.of X) (k + 1)}
    (hs : SRepresents (X := X) s x) :
    (familyComparison U R (ModuleCat.of R R) (k + 1) hU).hom
        (((relCochainComplex (familyNerve U) ⊥ R (ModuleCat.of R R)).homologyπ (k + 1)).hom z) =
      x ↔ ∃ Θ, Compares U Θ (nerveFun (((relCochainComplex (familyNerve U) ⊥ R
        (ModuleCat.of R R)).iCycles (k + 1)).hom z)) s := by
  refine Iff.trans ?_ (exists_d_eq_iff _ s)
  have hI := isIso_cohomologyMap_cechTotalAugmentation U R (ModuleCat.of R R) (k + 1) hU
  obtain ⟨hc, rfl⟩ := hs
  let C := (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)).obj X).linearYonedaObj R (ModuleCat.of R R)
  let T := (coveringTotal U R).linearYonedaObj R (ModuleCat.of R R)
  let w : C.cycles (k + 1) := C.moduleCatCyclesMk (scochain (X := X) s) (k + 2) (by simp) hc
  have hw : (C.iCycles (k + 1)).hom w = singularHom s :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  let a := cochainMap (familyAugmentation U R) (ModuleCat.of R R)
  let b := cochainMap (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)) (ModuleCat.of R R)
  have h1 : (familyComparison U R (ModuleCat.of R R) (k + 1) hU).hom
        (((relCochainComplex (familyNerve U) ⊥ R (ModuleCat.of R R)).homologyπ (k + 1)).hom z) =
      ResidueTwo.cls (scochain (X := X) s) hc ↔
      (T.homologyπ (k + 1)).hom ((HomologicalComplex.cyclesMap a (k + 1)).hom z) =
        (T.homologyπ (k + 1)).hom ((HomologicalComplex.cyclesMap b (k + 1)).hom w) := by
    have e1 := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
      (k := R) (Y := ModuleCat.of R R) (familyAugmentation U R) (k + 1) z
    have e2 := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
      (k := R) (Y := ModuleCat.of R R)
      (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)) (k + 1) w
    refine Iff.trans ?_ (Iff.of_eq (congrArg₂ (· = ·) e1 e2))
    let f := Smith.cohomologyMap (TauCeti.cechTotalAugmentation U (ModuleCat.of R R))
      (ModuleCat.of R R) (k + 1)
    have h2 : ∀ u, f.hom ((inv f).hom u) = u := fun u =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsIso.inv_hom_id f)) u
    have h3 : ∀ v, (inv f).hom (f.hom v) = v := fun v =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsIso.hom_inv_id f)) v
    have hinv : ∀ u v, (inv f).hom u = v ↔ u = f.hom v := fun u v =>
      ⟨fun h => h ▸ (h2 u).symm, fun h => h ▸ h3 v⟩
    exact hinv _ _
  refine h1.trans ((T.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ k) _ _).trans ?_)
  have e3 := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
    (k := R) (Y := ModuleCat.of R R) (familyAugmentation U R) (k + 1) z
  have e4 := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
    (k := R) (Y := ModuleCat.of R R)
    (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)) (k + 1) w
  refine exists_congr fun Φ => Iff.of_eq (congrArg (_ = ·) (congrArg₂ (· - ·) e3 (e4.trans ?_)))
  exact congrArg (_ ≫ ·) hw

/-- The form of `Cech.familyComparison_eq_iff` for a degree `n ≠ 0`. -/
theorem familyComparison_eq_iff' (hU : ⋃ i, (U i : Set X) = Set.univ) {n : ℕ} (hn : n ≠ 0)
    (z : (relCochainComplex (familyNerve U) ⊥ R (ModuleCat.of R R)).cycles n)
    {s : C(ObSimplex (n + 1), X) → R} {x : TopComb.CohomologyGroup R (TopCat.of X) n}
    (hs : SRepresents (X := X) s x) :
    (familyComparison U R (ModuleCat.of R R) n hU).hom
        (((relCochainComplex (familyNerve U) ⊥ R (ModuleCat.of R R)).homologyπ n).hom z) =
      x ↔ ∃ Θ, Compares U Θ (nerveFun (((relCochainComplex (familyNerve U) ⊥ R
        (ModuleCat.of R R)).iCycles n).hom z)) s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact familyComparison_eq_iff hU z hs

/-- The entries of a small tuple span a face of the nerve. -/
theorem IsSmall.image_mem {p q : ℕ} {a : Fin (p + 1) → ι} {σ : C(ObSimplex (q + 1), X)}
    (hs : IsSmall U a σ) (hn : ∀ i, (U (a i) : Set X).Nonempty) :
    univ.image (fun i => ⟨a i, hn i⟩ : Fin (p + 1) → FamilyVertex U) ∈ familyNerve U := by
  refine ⟨univ_nonempty.image _, σ (Classical.arbitrary _), Set.mem_iInter₂.2 fun i hi => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
  exact hs.2 j _

theorem nerveFun_apply (φ : (familyChains U R).X k ⟶ ModuleCat.of R R) {a : Fin (k + 1) → ι}
    (h : ∀ i, (U (a i) : Set X).Nonempty) : nerveFun φ a =
      tupleEval (K := familyNerve U) (L := ⊥) (M := ModuleCat.of R R) φ fun i => ⟨a i, h i⟩ :=
  dite_eq_left h

/-- The product of two cocycles of the nerve, as functions of small tuples. -/
theorem nerveFun_cup {m n : ℕ} (h : k + l = n)
    (φ : (familyChains U R).X k ⟶ ModuleCat.of R R)
    (ψ : (familyChains U R).X l ⟶ ModuleCat.of R R) {a : Fin (n + 1) → ι}
    {σ : C(ObSimplex (m + 1), X)} (hs : IsSmall U a σ) :
    nerveFun (cupCochain (K := familyNerve U) (L₁ := ⊥) (L₂ := ⊥) ⊥
      (LinearMap.mul R R : ModuleCat.of R R →ₗ[R] ModuleCat.of R R →ₗ[R] ModuleCat.of R R) n φ ψ)
        a = cupFun h (nerveFun φ) (nerveFun ψ) a := by
  have hn : ∀ i, (U (a i) : Set X).Nonempty := fun i => ⟨_, hs.2 i (Classical.arbitrary _)⟩
  have hL : CupCompatible (familyNerve U) ⊥ ⊥ ⊥ := fun s _ hs => (hs : False).elim
  refine (nerveFun_apply _ hn).trans ?_
  refine (tupleEval_cupCochain _ hL h φ ψ (fun i j hij => hs.1 hij) (hs.image_mem hn)).trans ?_
  rw [cupFun, nerveFun_apply φ (a := a ∘ front h) fun _ => hn _,
    nerveFun_apply ψ (a := a ∘ back h) fun _ => hn _]
  refine congrArg₂ (· * ·) (congrArg (tupleEval φ) (funext fun i => ?_))
    (congrArg (tupleEval ψ) (funext fun i => ?_))
  · exact seqExt_apply_of_le _ (by omega)
  · exact seqExt_apply_of_le (fun j => (⟨a j, hn j⟩ : FamilyVertex U))
      (show k + (i : ℕ) ≤ n by omega)

/-- The function of a cocycle of the nerve is a cocycle on the small tuples. -/
theorem coboundary_nerveFun {m : ℕ}
    (z : (relCochainComplex (familyNerve U) ⊥ R (ModuleCat.of R R)).cycles k)
    {a : Fin (k + 2) → ι} {σ : C(ObSimplex (m + 1), X)} (hs : IsSmall U a σ) :
    coboundary (nerveFun (((relCochainComplex (familyNerve U) ⊥ R
      (ModuleCat.of R R)).iCycles k).hom z)) a = 0 := by
  have hn : ∀ i, (U (a i) : Set X).Nonempty := fun i => ⟨_, hs.2 i (Classical.arbitrary _)⟩
  have h1 : (relChainComplex (familyNerve U) ⊥ R).d (k + 1) k ≫
      ((relCochainComplex (familyNerve U) ⊥ R (ModuleCat.of R R)).iCycles k).hom z = 0 :=
    TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ _
  have h2 := tupleEval_d (((relCochainComplex (familyNerve U) ⊥ R
    (ModuleCat.of R R)).iCycles k).hom z) (hs.image_mem hn)
  rw [h1, tupleEval_zero] at h2
  rw [h2, coboundary]
  refine Finset.sum_congr rfl fun j _ => (neg_one_pow_zsmul R _ _).trans (congrArg _ ?_)
  exact nerveFun_apply _ (a := a ∘ j.succAbove) fun _ => hn _

/-- **The comparison map of a covering family respects cup products**, in positive degrees. -/
theorem familyComparison_cupHom (hU : ⋃ i, (U i : Set X) = Set.univ) {n : ℕ}
    (h : k + 1 + (l + 1) = n) (hL : CupCompatible (familyNerve U) ⊥ ⊥ ⊥)
    (x : relCohomology (familyNerve U) ⊥ R (ModuleCat.of R R) (k + 1))
    (y : relCohomology (familyNerve U) ⊥ R (ModuleCat.of R R) (l + 1)) :
    (familyComparison U R (ModuleCat.of R R) n hU).hom (cupHom (LinearMap.mul R R :
      ModuleCat.of R R →ₗ[R] ModuleCat.of R R →ₗ[R] ModuleCat.of R R) hL h x y) =
      cohomologyCup (X := X) h ((familyComparison U R (ModuleCat.of R R) (k + 1) hU).hom x)
        ((familyComparison U R (ModuleCat.of R R) (l + 1) hU).hom y) := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ x
  obtain ⟨w, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ y
  obtain ⟨s, hs⟩ := exists_sRepresents (X := X) ((familyComparison U R (ModuleCat.of R R)
    (k + 1) hU).hom (((relCochainComplex (familyNerve U) ⊥ R
      (ModuleCat.of R R)).homologyπ (k + 1)).hom z))
  obtain ⟨t, ht⟩ := exists_sRepresents (X := X) ((familyComparison U R (ModuleCat.of R R)
    (l + 1) hU).hom (((relCochainComplex (familyNerve U) ⊥ R
      (ModuleCat.of R R)).homologyπ (l + 1)).hom w))
  obtain ⟨Θ, H⟩ := (familyComparison_eq_iff hU z hs).1 rfl
  obtain ⟨Θ', H'⟩ := (familyComparison_eq_iff hU w ht).1 rfl
  subst h
  have key := H.product H' (fun a σ hσ => coboundary_nerveFun w hσ) hs.scob_eq_zero
  have h1 := (familyComparison_eq_iff' hU (n := k + 1 + (l + 1)) (by omega)
    ((cupPairing (LinearMap.mul R R : ModuleCat.of R R →ₗ[R] ModuleCat.of R R →ₗ[R]
      ModuleCat.of R R) hL).cycles (k + 1) (l + 1) (k + 1 + (l + 1)) rfl z w) (hs.cup rfl ht)).2
    ⟨_, key.congr fun a σ hσ => ?_⟩
  · refine Eq.trans ?_ h1
    exact congrArg (familyComparison U R (ModuleCat.of R R) (k + 1 + (l + 1)) hU).hom
      (cupHom_homologyπ _ hL rfl z w)
  · rw [iCycles_cupPairing_cycles]
    exact (nerveFun_cup rfl _ _ hσ).symm

/-- **The comparison map of a covering respects cup products**, in positive degrees. -/
theorem coveringLeg_cupHom (𝒰 : Covering X) {p q n : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (h : p + q = n)
    (hL : CupCompatible 𝒰.nerve (𝒰.subnerve .rel ∅) (𝒰.subnerve .rel ∅) (𝒰.subnerve .rel ∅))
    (x : relCohomology 𝒰.nerve (𝒰.subnerve .rel ∅) R (ModuleCat.of R R) p)
    (y : relCohomology 𝒰.nerve (𝒰.subnerve .rel ∅) R (ModuleCat.of R R) q) :
    (coveringLeg R (ModuleCat.of R R) n 𝒰).hom (cupHom (LinearMap.mul R R :
      ModuleCat.of R R →ₗ[R] ModuleCat.of R R →ₗ[R] ModuleCat.of R R) hL h x y) =
      cohomologyCup (X := X) h ((coveringLeg R (ModuleCat.of R R) p 𝒰).hom x)
        ((coveringLeg R (ModuleCat.of R R) q 𝒰).hom y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  have hL' : CupCompatible (familyNerve (coveringFamily 𝒰)) ⊥ ⊥ ⊥ :=
    fun s _ hs => (hs : False).elim
  have hv : ∀ ⦃s : Finset (FamilyVertex (coveringFamily 𝒰))⦄,
      s ∈ (⊥ : PreAbstractSimplicialComplex (FamilyVertex (coveringFamily 𝒰))) →
        s.image (toNerveMap (coveringVertex 𝒰) (coe_coveringFamily_subset_coveringVertex 𝒰)) ∈
          𝒰.subnerve .rel ∅ := fun _ h => (h : False).elim
  have key := cupHom_naturality (R := R) (M₁ := ModuleCat.of R R) (M₂ := ModuleCat.of R R)
    (M₃ := ModuleCat.of R R) (LinearMap.mul R R) (toNerveMap (coveringVertex 𝒰)
      (coe_coveringFamily_subset_coveringVertex 𝒰)) hL hL' hv hv hv h x y
  refine (congrArg (familyComparison (coveringFamily 𝒰) R (ModuleCat.of R R) n
    (iUnion_coveringFamily 𝒰)).hom key).trans ?_
  exact familyComparison_cupHom (iUnion_coveringFamily 𝒰) h hL' _ _

/-- **The comparison map from Čech to singular cohomology respects cup products** of classes of
positive degree. -/
theorem cechToSingular_cup {p q n : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (h : p + q = n)
    (hC : (∅ : Set X) ⊆ ∅ ∪ ∅) (x : cohomology PUnit.{1} X ∅ (ModuleCat.of R R) p)
    (y : cohomology PUnit.{1} X ∅ (ModuleCat.of R R) q) :
    (cechToSingular X R (ModuleCat.of R R) n).hom (cup (M₁ := ModuleCat.of R R)
      (M₂ := ModuleCat.of R R) (M₃ := ModuleCat.of R R) (LinearMap.mul R R) hC h x y) =
      cohomologyCup (X := X) h ((cechToSingular X R (ModuleCat.of R R) p).hom x)
        ((cechToSingular X R (ModuleCat.of R R) q).hom y) := by
  obtain ⟨𝒰, a, b, rfl, rfl⟩ := exists_rep_toCohomology₂ x y
  have e (m : ℕ) (z) : (cechToSingular X R (ModuleCat.of R R) m).hom
      ((toCohomology .rel ∅ (ModuleCat.of R R) m 𝒰).hom z) =
        (coveringLeg R (ModuleCat.of R R) m 𝒰).hom z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (toCohomology_cechToSingular R (ModuleCat.of R R) m 𝒰)) z
  rw [cup_toCohomology_self]
  refine (e n _).trans ((coveringLeg_cupHom 𝒰 hp hq h _ a b).trans ?_)
  exact (congrArg₂ (fun u v => cohomologyCup (X := X) h u v) (e p a) (e q b)).symm

end TopComb.Cech
