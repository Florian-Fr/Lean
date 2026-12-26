module

public import TopComb.Cech.SingularComparisonColimit
public import TopComb.Cech.NerveMaps.SingularFunctions
public import TopComb.Cech.NerveMaps.PointCoverings
public import TopComb.InvolutionInfiniteOrder.DoubleLeibniz

@[expose] public section

/-!
# Cochains of the Čech–singular total complex as functions

Let `U` be a family of open sets of a space `X`, indexed by a linearly ordered type `ι`. A cochain
of degree `n` of the total complex of the Čech double complex of singular chains is a family of
functions `F_{p,q}(a; σ)`, `p + q = n`, of an increasing tuple `a = (i₀ < ⋯ < iₚ)` of indices and a
map `σ : Δ^q → X` into `U_{i₀} ∩ ⋯ ∩ U_{iₚ}` (`Cech.IsSmall`).

* `Cech.totalValues Φ`: the functions of a cochain `Φ`; `Cech.ofValues Θ`: the cochain of a family;
* `Cech.totalValues_d`: the coboundary is the total coboundary of families of functions;
* `Cech.totalValues_familyAugmentation`, `Cech.totalValues_cechTotalAugmentation`: the functions of
  the cochains that come from the nerve and from `X`.
-/

noncomputable section

open CategoryTheory Limits Opposite Finset TopologicalSpace AbstractSimplicialComplex
open TopComb.NerveMaps TopComb.TopObstruction TopComb.Smith TopComb.AlexanderSpanier
open scoped Simplicial

namespace TopComb.Cech

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X) (R : Type) [CommRing R]

/-- The total complex of the Čech double complex of singular chains. -/
abbrev coveringTotal : ChainComplex (ModuleCat.{0} R) ℕ :=
  (familyDoubleComplex U R).total (ComplexShape.down ℕ)

/-- **The cells of bidegree `(p, q)`**: a set `s` of `p + 1` indices and a singular `q`-simplex of
`U_s`. -/
abbrev TotalCell (p q : ℕ) : Type :=
  Σ s : {s : Finset ι // #s = p + 1}, (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.1.inf U))) _⦋q⦌

variable {U R} {p q n : ℕ}

/-- The tuple of indices of a cell. -/
def TotalCell.tuple (c : TotalCell U p q) : Fin (p + 1) → ι :=
  c.1.1.orderEmbOfFin c.1.2

/-- The map of the simplex to `X` of a cell. -/
def TotalCell.simplex (c : TotalCell U p q) : C(ObSimplex (q + 1), X) :=
  (Opens.inclusion' (c.1.1.inf U)).hom.comp (TopCat.toSSetObjEquiv _ (op ⦋q⦌) c.2)

/-- **The small pairs** of a tuple `a` of indices and a map `σ` of the simplex: `a` is increasing,
and `σ` maps into `U i` for the entries `i` of `a`. -/
def IsSmall (U : ι → Opens X) (a : Fin (p + 1) → ι) (σ : C(ObSimplex (q + 1), X)) : Prop :=
  StrictMono a ∧ ∀ i t, σ t ∈ U (a i)

omit [LinearOrder ι] in
theorem mem_inf_iff {s : Finset ι} {x : X} : x ∈ s.inf U ↔ ∀ i ∈ s, x ∈ U i := by
  change x ∈ ((s.inf U : Opens X) : Set X) ↔ _
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf]
  simp

theorem TotalCell.isSmall (c : TotalCell U p q) : IsSmall U c.tuple c.simplex :=
  ⟨OrderEmbedding.strictMono _, fun _ t => mem_inf_iff.1
    (TopCat.toSSetObjEquiv _ (op ⦋q⦌) c.2 t).2 _ (Finset.orderEmbOfFin_mem _ _ _)⟩

/-- Every small pair is the pair of a cell. -/
theorem IsSmall.exists_cell {a : Fin (p + 1) → ι} {σ : C(ObSimplex (q + 1), X)}
    (h : IsSmall U a σ) : ∃ c : TotalCell U p q, c.tuple = a ∧ c.simplex = σ := by
  have hs : #(univ.image a) = p + 1 := by
    rw [card_image_of_injective _ h.1.injective, card_fin]
  let τ : C(ObSimplex (q + 1), (Opens.toTopCat X).obj ((univ.image a).inf U)) :=
    ⟨fun t => ⟨σ t, mem_inf_iff.2 fun _ hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
      exact h.2 j t⟩, σ.continuous.subtype_mk _⟩
  refine ⟨⟨⟨univ.image a, hs⟩, (TopCat.toSSetObjEquiv _ (op ⦋q⦌)).symm τ⟩, ?_, ?_⟩
  · exact (Finset.orderEmbOfFin_unique hs (fun i => Finset.mem_image_of_mem a (mem_univ i))
      h.1).symm
  · rw [TotalCell.simplex, Equiv.apply_symm_apply]
    rfl

/-- A cell is determined by its pair. -/
theorem TotalCell.ext_pair {c c' : TotalCell U p q} (h : c.tuple = c'.tuple)
    (h' : c.simplex = c'.simplex) : c = c' := by
  obtain ⟨⟨s, hs⟩, x⟩ := c
  obtain ⟨⟨s', hs'⟩, x'⟩ := c'
  have e : s = s' := by
    have h1 := congrArg Set.range h
    simp only [TotalCell.tuple, Finset.range_orderEmbOfFin] at h1
    exact Finset.coe_injective h1
  subst e
  refine congrArg (Sigma.mk _) ((TopCat.toSSetObjEquiv _ (op ⦋q⦌)).injective ?_)
  exact ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h' t)

/-- The value of a cochain on a cell. -/
def totalCellValue (Φ : (coveringTotal U R).X n ⟶ ModuleCat.of R R) (h : p + q = n)
    (c : TotalCell U p q) : R :=
  (cechι U R c.2 ≫ (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) c.1).f q ≫
    (familyDoubleComplex U R).ιTotal (ComplexShape.down ℕ) p q n h ≫ Φ).hom 1

/-- Cochains with the same values are equal. -/
theorem total_hom_ext {Φ Ψ : (coveringTotal U R).X n ⟶ ModuleCat.of R R}
    (h : ∀ p q (h : p + q = n) (c : TotalCell U p q), totalCellValue Φ h c = totalCellValue Ψ h c) :
    Φ = Ψ := by
  refine HomologicalComplex₂.total.hom_ext _ fun p q hpq => ?_
  refine TauCeti.cechDoubleComplex_X_X_hom_ext U (ModuleCat.of R R) (fun s => ?_)
  refine cechι_hom_ext (s := s.1) R (fun x => ?_)
  exact ModuleCat.hom_ext (LinearMap.ext_ring (h p q hpq ⟨s, x⟩))

/-- The pair of a cell. -/
def TotalCell.pair (c : TotalCell U p q) : (Fin (p + 1) → ι) × C(ObSimplex (q + 1), X) :=
  (c.tuple, c.simplex)

theorem TotalCell.pair_injective :
    Function.Injective (TotalCell.pair : TotalCell U p q → _) := fun _ _ h =>
  TotalCell.ext_pair (congrArg Prod.fst h) (congrArg Prod.snd h)

variable (X ι R) in
/-- Families of functions of tuples of indices and maps of simplices. -/
abbrev ValueFamily : Type := ∀ p q : ℕ, (Fin (p + 1) → ι) → C(ObSimplex (q + 1), X) → R

/-- **The functions of a cochain** of the total complex, zero on the pairs that are not small. -/
def totalValues (Φ : (coveringTotal U R).X n ⟶ ModuleCat.of R R) : ValueFamily X ι R :=
  fun p q a σ => if h : p + q = n then
    Function.extend TotalCell.pair (totalCellValue Φ h) (fun _ => 0) (a, σ) else 0

theorem totalValues_cell (Φ : (coveringTotal U R).X n ⟶ ModuleCat.of R R) (h : p + q = n)
    (c : TotalCell U p q) : totalValues Φ p q c.tuple c.simplex = totalCellValue Φ h c := by
  rw [totalValues, dite_eq_left h]
  exact TotalCell.pair_injective.extend_apply _ _ c

/-- **The cochain of a family of functions.** -/
def ofValues (Θ : ValueFamily X ι R) (n : ℕ) : (coveringTotal U R).X n ⟶ ModuleCat.of R R :=
  (familyDoubleComplex U R).totalDesc fun p q _ =>
    Cofan.IsColimit.desc (TauCeti.isColimitCechDoubleComplexXCofan U (ModuleCat.of R R) p q)
      fun s => Cofan.IsColimit.desc (SSet.isColimitChainComplexXCofan _ _ q) fun x =>
        ModuleCat.ofHom (LinearMap.toSpanSingleton R R
          (Θ p q (TotalCell.tuple ⟨s, x⟩) (TotalCell.simplex ⟨s, x⟩)))

theorem cellValue_ofValues (Θ : ValueFamily X ι R) (h : p + q = n) (c : TotalCell U p q) :
    totalCellValue (ofValues Θ n) h c = Θ p q c.tuple c.simplex := by
  have h1 : cechι U R c.2 ≫ (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) c.1).f q ≫
      (familyDoubleComplex U R).ιTotal (ComplexShape.down ℕ) p q n h ≫ ofValues Θ n =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R R (Θ p q c.tuple c.simplex)) := by
    rw [ofValues, HomologicalComplex₂.ι_totalDesc]
    refine (congrArg (cechι U R c.2 ≫ ·) (Cofan.IsColimit.fac
      (TauCeti.isColimitCechDoubleComplexXCofan U (ModuleCat.of R R) p q) _ c.1)).trans ?_
    exact Cofan.IsColimit.fac (SSet.isColimitChainComplexXCofan _ _ q) _ c.2
  rw [totalCellValue, h1]
  exact one_smul R _

theorem totalValues_ofValues (Θ : ValueFamily X ι R) (h : p + q = n) {a : Fin (p + 1) → ι}
    {σ : C(ObSimplex (q + 1), X)} (hs : IsSmall U a σ) :
    totalValues (U := U) (ofValues Θ n) p q a σ = Θ p q a σ := by
  obtain ⟨c, rfl, rfl⟩ := hs.exists_cell
  rw [totalValues_cell _ h, cellValue_ofValues]

/-! ### The coboundary -/

omit [LinearOrder ι] in
@[reassoc]
theorem cechι_map_general {s t : Finset ι} (hts : t ⊆ s) {q : ℕ}
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋q⦌) :
    cechι U R x ≫
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map ((Opens.toTopCat X).map
            (homOfLE (Finset.inf_mono hts)))).f q =
      cechι U R ((TopCat.toSSet.map ((Opens.toTopCat X).map
        (homOfLE (Finset.inf_mono hts)))).app _ x) :=
  SSet.ι_chainComplexMap_f _ _ _ _ x

/-- The cell with the index `i` deleted. -/
def TotalCell.erase (c : TotalCell U (p + 1) q) (i : c.1.1) : TotalCell U p q :=
  ⟨⟨c.1.1.erase i, by rw [Finset.card_erase_of_mem i.2, c.1.2, Nat.add_sub_cancel]⟩,
    (TopCat.toSSet.map ((Opens.toTopCat X).map
      (homOfLE (Finset.inf_mono (Finset.erase_subset i.1 c.1.1))))).app _ c.2⟩

theorem TotalCell.simplex_erase (c : TotalCell U (p + 1) q) (i : c.1.1) :
    (c.erase i).simplex = c.simplex := rfl

theorem TotalCell.tuple_mem (c : TotalCell U p q) (j : Fin (p + 1)) : c.tuple j ∈ c.1.1 :=
  Finset.orderEmbOfFin_mem _ _ _

theorem TotalCell.tuple_erase (c : TotalCell U (p + 1) q) (j : Fin (p + 2)) :
    (c.erase ⟨c.tuple j, c.tuple_mem j⟩).tuple = c.tuple ∘ j.succAbove := by
  refine (Finset.orderEmbOfFin_unique _ (fun i => ?_) ?_).symm
  · exact Finset.mem_erase.2 ⟨fun h => Fin.succAbove_ne j i
      ((Finset.orderEmbOfFin _ c.1.2).injective h), c.tuple_mem _⟩
  · exact (OrderEmbedding.strictMono _).comp j.strictMono_succAbove

/-- The horizontal boundary on a cell. -/
theorem hom_d_one (Φ : (coveringTotal U R).X n ⟶ ModuleCat.of R R) (h : p + q = n)
    (c : TotalCell U (p + 1) q) :
    (cechι U R c.2 ≫ (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) c.1).f q ≫
      ((familyDoubleComplex U R).d (p + 1) p).f q ≫
        (familyDoubleComplex U R).ιTotal (ComplexShape.down ℕ) p q n h ≫ Φ).hom 1 =
      coboundary (fun b => totalValues Φ p q b c.simplex) c.tuple := by
  have h1 : cechι U R c.2 ≫ (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) c.1).f q ≫
      ((familyDoubleComplex U R).d (p + 1) p).f q ≫
        (familyDoubleComplex U R).ιTotal (ComplexShape.down ℕ) p q n h ≫ Φ =
      ∑ i : c.1.1, ((-1 : ℤ) ^ #(c.1.1.filter (· < i.1))) • (cechι U R (c.erase i).2 ≫
        (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) (c.erase i).1).f q ≫
          (familyDoubleComplex U R).ιTotal (ComplexShape.down ℕ) p q n h ≫ Φ) := by
    rw [TauCeti.cechDoubleComplexι_f_comp_d_f_assoc, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
    exact congrArg _ (cechι_map_general_assoc (R := R) (Finset.erase_subset i.1 c.1.1) c.2 _)
  rw [h1, ModuleCat.hom_sum, LinearMap.sum_apply, coboundary]
  let e : Fin (p + 2) → c.1.1 := fun j => ⟨c.tuple j, c.tuple_mem j⟩
  have he : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨fun j k hjk => ?_, ?_⟩
    · exact (Finset.orderEmbOfFin _ c.1.2).injective (congrArg Subtype.val hjk)
    · rw [Fintype.card_fin, Fintype.card_coe, c.1.2]
  refine (Fintype.sum_bijective e he _ _ fun j => ?_).symm
  have h2 : #(c.1.1.filter (· < (e j).1)) = j :=
    Finset.card_filter_lt_orderEmbOfFin c.1.1 c.1.2 j
  rw [h2, ← c.tuple_erase j, ← c.simplex_erase (e j), totalValues_cell Φ h]
  rfl

/-- The vertical boundary on a cell. -/
theorem hom_d_two (Φ : (coveringTotal U R).X n ⟶ ModuleCat.of R R) (h : p + q = n)
    (c : TotalCell U p (q + 1)) :
    (cechι U R c.2 ≫ (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) c.1).f (q + 1) ≫
      ((familyDoubleComplex U R).X p).d (q + 1) q ≫
        (familyDoubleComplex U R).ιTotal (ComplexShape.down ℕ) p q n h ≫ Φ).hom 1 =
      scob (totalValues Φ p q c.tuple) c.simplex := by
  rw [TauCeti.cechDoubleComplexι_f_comp_d_assoc, cechι_d_assoc, Preadditive.sum_comp,
    ModuleCat.hom_sum, LinearMap.sum_apply, scob]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp]
  exact congrArg _ (totalValues_cell Φ h ⟨c.1, (TopCat.toSSet.obj _).δ j c.2⟩).symm

/-- The total coboundary of a family of functions. -/
def valueCob (Θ : ValueFamily X ι R) : ValueFamily X ι R := fun p q a σ =>
  (match p, a with
    | 0, _ => 0
    | p + 1, a => coboundary (fun b => Θ p q b σ) a) +
  (-1) ^ p * (match q, σ with
    | 0, _ => 0
    | q + 1, σ => scob (Θ p q a) σ)

/-- **The coboundary of a cochain** of the total complex. -/
theorem totalValues_d (Φ : (coveringTotal U R).X n ⟶ ModuleCat.of R R) (h : p + q = n + 1)
    {a : Fin (p + 1) → ι} {σ : C(ObSimplex (q + 1), X)} (hs : IsSmall U a σ) :
    totalValues ((coveringTotal U R).d (n + 1) n ≫ Φ) p q a σ =
      valueCob (totalValues Φ) p q a σ := by
  obtain ⟨c, rfl, rfl⟩ := hs.exists_cell
  rw [totalValues_cell _ h, totalCellValue]
  have e : (coveringTotal U R).d (n + 1) n = (familyDoubleComplex U R).D₁ (ComplexShape.down ℕ)
      (n + 1) n + (familyDoubleComplex U R).D₂ (ComplexShape.down ℕ) (n + 1) n := rfl
  rw [e, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc, ModuleCat.hom_add,
    LinearMap.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rcases p with _ | p
    · rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_comp, comp_zero, comp_zero]
      rfl
    · rw [HomologicalComplex₂.d₁_eq (h := (by simp : (ComplexShape.down ℕ).Rel (p + 1) p))
        (h' := (by change p + q = n; omega))]
      refine Eq.trans ?_ (hom_d_one Φ (by omega) c)
      refine congrArg (fun φ => ModuleCat.Hom.hom φ 1) ?_
      have e1 : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (p + 1, q) = 1 := rfl
      rw [e1, one_smul, Category.assoc]
  · rcases q with _ | q
    · rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), zero_comp, comp_zero, comp_zero]
      exact (mul_zero _).symm
    · rw [HomologicalComplex₂.d₂_eq (h := (by simp : (ComplexShape.down ℕ).Rel (q + 1) q))
        (h' := (by change p + q = n; omega))]
      have e2 : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (p, q + 1) = (-1) ^ p := rfl
      refine Eq.trans ?_ (congrArg ((-1 : R) ^ p * ·) (hom_d_two Φ (by omega) c))
      rw [e2, Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        Preadditive.comp_zsmul, Category.assoc, ModuleCat.hom_zsmul, LinearMap.smul_apply,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, neg_one_pow_zsmul R, smul_eq_mul]

/-! ### The cochains of the nerve and of the space -/

/-- The function of tuples of indices of a cochain of the nerve, zero on the tuples with an empty
member. -/
def nerveFun {k : ℕ} (φ : (familyChains U R).X k ⟶ ModuleCat.of R R) : (Fin (k + 1) → ι) → R :=
  open Classical in
  fun a => if h : ∀ i, (U (a i) : Set X).Nonempty then
    tupleEval (K := familyNerve U) (L := ⊥) (M := ModuleCat.of R R) φ fun i => ⟨a i, h i⟩ else 0

theorem totalValues_familyAugmentation_zero (φ : (familyChains U R).X n ⟶ ModuleCat.of R R)
    {a : Fin (n + 1) → ι} {σ : C(ObSimplex 1, X)} (hs : IsSmall U a σ) :
    totalValues ((familyAugmentation U R).f n ≫ φ) n 0 a σ = nerveFun φ a := by
  obtain ⟨c, rfl, rfl⟩ := hs.exists_cell
  have hn : ∀ i, (U (c.tuple i) : Set X).Nonempty := fun i => ⟨_, hs.2 i (Classical.arbitrary _)⟩
  rw [totalValues_cell _ (add_zero n), totalCellValue, ιTotal_familyAugmentation_f_zero_assoc,
    ι_nerveAugmentationF_assoc, cechι_nerveAugmentationSummand'_assoc, nerveFun,
    dite_eq_left hn]
  have e : (fun i => ⟨c.tuple i, hn i⟩ : Fin (n + 1) → FamilyVertex U) =
      (familyCell c.1.1 c.1.2 (nonempty_iInter_of_simplex c.2)).cell.vertexEmbedding := by
    refine Finset.orderEmbOfFin_unique (familyCell c.1.1 c.1.2 (nonempty_iInter_of_simplex
      c.2)).cell.2 (fun i => ?_) (fun i j h => ?_) |>.trans
        (Finset.orderEmbOfFin_unique _ (RealizationCell.vertexEmbedding_mem _)
          (RealizationCell.strictMono_vertexEmbedding _)).symm
    · classical
      exact Finset.mem_subtype.2 (c.tuple_mem i)
    · exact (OrderEmbedding.strictMono _ h : c.tuple i < c.tuple j)
  rw [e, tupleEval_vertexEmbedding]
  rfl

theorem totalValues_familyAugmentation_succ (φ : (familyChains U R).X n ⟶ ModuleCat.of R R)
    (h : p + (q + 1) = n) {a : Fin (p + 1) → ι} {σ : C(ObSimplex (q + 2), X)}
    (hs : IsSmall U a σ) :
    totalValues ((familyAugmentation U R).f n ≫ φ) p (q + 1) a σ = 0 := by
  obtain ⟨c, rfl, rfl⟩ := hs.exists_cell
  rw [totalValues_cell _ h, totalCellValue, ιTotal_familyAugmentation_f_succ_assoc U R p q n h,
    zero_comp, comp_zero, comp_zero]
  rfl

/-- A singular cochain as a map of the chains. -/
def singularHom (s : C(ObSimplex (n + 1), X) → R) :
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R)).obj X).X n ⟶ ModuleCat.of R R :=
  scochain (X := X) s

omit [LinearOrder ι] in
theorem ι_singularHom (s : C(ObSimplex (n + 1), X) → R) (x : (TopCat.toSSet.obj X) _⦋n⦌) :
    (SSet.ιChainComplex (R := ModuleCat.of R R) (TopCat.toSSet.obj X) x ≫ singularHom s).hom 1 =
      s (X.toSSetObjEquiv (op ⦋n⦌) x) :=
  (TauCeti.cochainValuesEquiv_apply R (ModuleCat.of R R) (TopCat.toSSet.obj X) n
    (singularHom s) x).symm.trans (values_scochain (X := X) s x)

theorem totalValues_cechTotalAugmentation_zero (s : C(ObSimplex (n + 1), X) → R)
    {a : Fin 1 → ι} {σ : C(ObSimplex (n + 1), X)} (hs : IsSmall U a σ) :
    totalValues ((TauCeti.cechTotalAugmentation U (ModuleCat.of R R)).f n ≫ singularHom s)
      0 n a σ = s σ := by
  obtain ⟨c, rfl, rfl⟩ := hs.exists_cell
  rw [totalValues_cell _ (zero_add n), totalCellValue]
  have h1 := TauCeti.cechDoubleComplexι_f_ιTotal_cechTotalAugmentation_f_assoc U
    (ModuleCat.of R R) c.1 n (singularHom s)
  rw [h1]
  refine (congrArg (fun φ => ModuleCat.Hom.hom φ 1) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ singularHom s) (SSet.ι_chainComplexMap_f _ _ _ _ c.2)))).trans ?_
  exact ι_singularHom s _

theorem totalValues_cechTotalAugmentation_succ (s : C(ObSimplex (n + 1), X) → R)
    (h : p + 1 + q = n) {a : Fin (p + 2) → ι} {σ : C(ObSimplex (q + 1), X)}
    (hs : IsSmall U a σ) :
    totalValues ((TauCeti.cechTotalAugmentation U (ModuleCat.of R R)).f n ≫ singularHom s)
      (p + 1) q a σ = 0 := by
  obtain ⟨c, rfl, rfl⟩ := hs.exists_cell
  rw [totalValues_cell _ h, totalCellValue,
    TauCeti.ιTotal_cechTotalAugmentation_f_succ_assoc U _ p q n h, zero_comp, comp_zero, comp_zero]
  rfl

end TopComb.Cech
