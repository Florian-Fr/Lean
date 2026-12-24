module

public import TopComb.SerreCollapse.OneSkeleton
public import TopComb.RelativeLerayHirsch.Borel

/-!
# Classes of lowest degree for locally trivial pairs

Let `(E, Z) → Y` be a pair over `Y` that is a product with fibre `(F, A)` over the members of a
countable open covering, and suppose that `H^*(F, A; k)` is a one-dimensional vector space in degree
`r` and zero in the other degrees. A class of degree `r` over a subset of a member of the covering
is then determined by its restrictions to the fibres. Hence classes over the members of the covering
that agree on the fibres can be glued, and there is a class of the whole pair with prescribed
restriction over the first member. This is the existence of the Thom class of an orientable
bundle whose fibre pairs have the cohomology of a disk and its boundary.

* `TopComb.BorelDimension.IsGenerator`: the condition on the fibre;
* `TopComb.BorelDimension.eq_zero_of_chart`: classes over a chart are detected by the fibres;
* `TopComb.BorelDimension.exists_class_of_cover`: the gluing.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat Topology TauCeti AlgebraicTopology

namespace TopComb.BorelDimension

open ConePair

variable {k : Type} [Field k] {r : ℕ}

local notation "kk" => ModuleCat.of k k

/-- The class `u ∈ Hʳ(P; k)` is a basis of the cohomology of the pair `P`. -/
def IsGenerator {P : TopPair.{0}} (u : P.singularCohomology kk k kk r) : Prop :=
  ∀ p : ℕ, LinearIndependent k (oneClass u p) ∧ ⊤ ≤ Submodule.span k (range (oneClass u p))

/-- A class of degree `r` is a basis of the cohomology if it is nonzero, all classes of degree `r`
are multiples of it, and the other groups vanish. -/
theorem isGenerator_of {P : TopPair.{0}} {u : P.singularCohomology kk k kk r} (hu : u ≠ 0)
    (h : ∀ v : P.singularCohomology kk k kk r, ∃ c : k, c • u = v)
    (h0 : ∀ p ≠ r, Subsingleton (P.singularCohomology kk k kk p)) : IsGenerator (k := k) u := by
  intro p
  rcases eq_or_ne p r with rfl | hp
  · have : Unique (PLift (p = p)) := ⟨⟨⟨rfl⟩⟩, fun _ ↦ rfl⟩
    refine ⟨linearIndependent_unique_iff.2 hu, fun v _ ↦ ?_⟩
    obtain ⟨c, rfl⟩ := h v
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨rfl⟩, rfl⟩)
  · have := h0 p hp
    have : IsEmpty (PLift (p = r)) := ⟨fun h ↦ hp h.down⟩
    exact ⟨linearIndependent_empty_type, fun v _ ↦ by
      rw [Subsingleton.elim v 0]; exact zero_mem _⟩

theorem IsGenerator.ne_zero {P : TopPair.{0}} {u : P.singularCohomology kk k kk r}
    (hu : IsGenerator (k := k) u) : u ≠ 0 := (hu r).1.ne_zero ⟨rfl⟩

/-! ### Detection on the fibres -/

section Detect

variable {F : TopCat.{0}} {A : Set F}

/-- The projection `S × (F, A) → (F, A)`. -/
def sndPair (S : TopCat.{0}) (A : Set F) : prodPair S A ⟶ TopPair.ofSubset A :=
  TopPair.ofSubsetMap (X := TopCat.of (S × F)) (ofHom (ContinuousMap.snd : C(S × F, F)))
    fun _ h ↦ h

theorem fiberIncl_comp_sndPair {S : TopCat.{0}} (x : S) :
    fiberIncl x A ≫ sndPair S A = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ by
    have h := fiberIncl_fst_apply x A y
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, h]
    exact TopPair.ofSubsetMap_fst_apply _ _ _)

/-- A class of degree `r` on `S × (F, A)` whose restrictions to the fibres vanish is zero. -/
theorem eq_zero_of_prodPair {u : (TopPair.ofSubset A).singularCohomology kk k kk r}
    (hu : IsGenerator (k := k) u) {S : TopCat.{0}}
    (v : (prodPair S A).singularCohomology kk k kk r)
    (hv : ∀ x : S, TopPair.singularCohomologyMap (fiberIncl x A) r v = 0) : v = 0 := by
  let c := TopPair.singularCohomologyMap (sndPair S A) r u
  have hc (x : S) : TopPair.singularCohomologyMap (fiberIncl x A) r c = u := by
    rw [← TopPair.singularCohomologyMap_comp_apply, fiberIncl_comp_sndPair,
      TopPair.singularCohomologyMap_id]
    rfl
  have hb := bijective_pullbackCup_of_oneClass (prodPairProj S A) c 0 r (zero_add r)
    (bijective_pairLerayHirsch_prodPair S A (oneClass c) (fun x p ↦ by
      rw [show (fun i ↦ TopPair.singularCohomologyMap (fiberIncl x A) p (oneClass c p i)) =
        oneClass u p from funext fun i ↦ by rw [singularCohomologyMap_oneClass, hc]]
      exact hu p) r)
  obtain ⟨a, rfl⟩ := hb.2 v
  have ha : a = 0 := by
    refine singularCohomologyZero_ext fun x ↦ ?_
    have h := TopPair.pullbackCup_naturality (K := k) (M := kk) (fiberIncl x A)
      (ofHom (ContinuousMap.const F PUnit.unit) : _ ⟶ TopCat.of PUnit) (prodPairProj S A)
      (ofHom (ContinuousMap.const PUnit x)) (TopCat.ext fun y ↦ by
        have h := fiberIncl_fst_apply x A y
        rw [ConcreteCategory.comp_apply, h]
        rfl) (zero_add r) c a
    rw [hv x, hc, eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (X := TopCat.of PUnit) PUnit.unit (TopCat.singularCohomologyMap _ 0 a), map_smul,
      singularCohomologyZeroEval_naturality] at h
    refine Eq.trans ((smul_eq_zero.1 h).resolve_right fun h0 ↦ hu.ne_zero ?_) (map_zero _).symm
    rw [singularCohomologyZeroOne_def] at h0
    exact (TopPair.pullbackCup_one _ _ (zero_add r) u).symm.trans h0
  rw [ha, map_zero]

variable {E Y : TopCat.{0}} {π : E ⟶ Y} {Z : Set E} {S : Set Y}

/-- A class of degree `r` over the domain of a chart whose restrictions to the fibres vanish is
zero. -/
theorem eq_zero_of_chart {u : (TopPair.ofSubset A).singularCohomology kk k kk r}
    (hu : IsGenerator (k := k) u) (C : PairChart A π Z S)
    (v : (overPair π Z S).singularCohomology kk k kk r)
    (hv : ∀ x (hx : x ∈ S), TopPair.singularCohomologyMap
      (overPairMap π (singleton_subset_iff.2 hx)) r v = 0) : v = 0 := by
  have hi := (ConcreteCategory.isIso_iff_bijective _).1 (C.isIso_pairMap (k := k) r)
  refine hi.1 (Eq.trans (eq_zero_of_prodPair hu _ fun x ↦ ?_) (map_zero _).symm)
  have hx (y : F) : (C.total (x, y) : E) ∈ π ⁻¹' {((C.baseHomeo x : S) : Y)} :=
    C.proj (x, y)
  let φ : TopPair.ofSubset A ⟶ overPair π Z {((C.baseHomeo x : S) : Y)} :=
    TopPair.ofHom (ofHom ⟨fun y ↦ ⟨C.total (x, y), hx y⟩, by fun_prop⟩)
      (ofHom ⟨fun y ↦ ⟨C.total (x, y.1), hx y, (C.mem_iff (x, y.1)).2 y.2⟩, by fun_prop⟩) rfl
  have h : fiberIncl x A ≫ C.pairMap =
      φ ≫ overPairMap π (singleton_subset_iff.2 (C.baseHomeo x).2) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ by
      have h := fiberIncl_fst_apply x A y
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, h]
      exact (overPairMap_fst_apply π Z (singleton_subset_iff.2 (C.baseHomeo x).2)
        ⟨C.total (x, y), hx y⟩).symm)
  rw [← TopPair.singularCohomologyMap_comp_apply, h, TopPair.singularCohomologyMap_comp_apply,
    hv _ (C.baseHomeo x).2, map_zero]

end Detect

/-! ### Gluing -/

section Glue

variable {E Y : TopCat.{0}} (π : E ⟶ Y) (Z : Set E)

/-- **Gluing of classes over a countable open covering.** Let `τ i` be classes over the members
`V i` of a countable open covering of `Y` that agree over the intersections. If classes of degree
`r` over an open subset of a member of the covering are determined by their restrictions to the
fibres, then there is a class of `(E, Z)` that restricts to `τ 0`. -/
theorem exists_class_of_cover {V : ℕ → Set Y} (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ)
    (hdet : ∀ i, ∀ S ⊆ V i, IsOpen S → ∀ v : (overPair π Z S).singularCohomology kk k kk r,
      (∀ x (hx : x ∈ S), TopPair.singularCohomologyMap
        (overPairMap π (singleton_subset_iff.2 hx)) r v = 0) → v = 0)
    (τ : ∀ i, (overPair π Z (V i)).singularCohomology kk k kk r)
    (hτ : ∀ i j, TopPair.singularCohomologyMap
        (overPairMap π (inter_subset_left : V i ∩ V j ⊆ V i)) r (τ i) =
      TopPair.singularCohomologyMap (overPairMap π (inter_subset_right : V i ∩ V j ⊆ V j)) r
        (τ j)) :
    ∃ v : (TopPair.ofSubset Z).singularCohomology kk k kk r,
      TopPair.singularCohomologyMap (restrictPreimagePairMap π Z (V 0)) r v = τ 0 := by
  let W : ℕ → Set Y := fun n ↦ ⋃ i ≤ n, V i
  have hW : Monotone W := fun m n h ↦ iUnion₂_subset fun i hi ↦
    subset_biUnion_of_mem (u := V) (show i ∈ {i | i ≤ n} from le_trans hi h)
  have hVW {i n : ℕ} (h : i ≤ n) : V i ⊆ W n :=
    subset_biUnion_of_mem (u := V) (show i ∈ {i | i ≤ n} from h)
  have hWo (n) : IsOpen (W n) := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hVo i
  have key (n) : ∃ c : (overPair π Z (W n)).singularCohomology kk k kk r, ∀ i (hi : i ≤ n),
      TopPair.singularCohomologyMap (overPairMap π (hVW hi)) r c = τ i := by
    induction n with
    | zero =>
      have h0 : W 0 ⊆ V 0 := iUnion₂_subset fun i hi ↦ by rw [Nat.le_zero.1 hi]
      refine ⟨TopPair.singularCohomologyMap (overPairMap π h0) r (τ 0), fun i hi ↦ ?_⟩
      obtain rfl := Nat.le_zero.1 hi
      rw [← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp, overPairMap_refl,
        TopPair.singularCohomologyMap_id]
      rfl
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      have hS : W n ∪ V (n + 1) = W (n + 1) := by
        ext y
        simp only [W, mem_union, mem_iUnion, exists_prop]
        constructor
        · rintro (⟨i, hi, hy⟩ | hy)
          exacts [⟨i, hi.trans n.le_succ, hy⟩, ⟨n + 1, le_rfl, hy⟩]
        · rintro ⟨i, hi, hy⟩
          rcases hi.lt_or_eq with h | rfl
          exacts [Or.inl ⟨i, Nat.lt_succ_iff.1 h, hy⟩, Or.inr hy]
      obtain ⟨d, hd₁, hd₂⟩ := exists_glue_overPair π Z hS
        ((hWo n).preimage continuous_subtype_val) ((hVo (n + 1)).preimage continuous_subtype_val)
        c (τ (n + 1)) (by
          rw [← sub_eq_zero]
          refine hdet (n + 1) _ inter_subset_right ((hWo n).inter (hVo (n + 1))) _ fun x hx ↦ ?_
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.1
          have hx' : {x} ⊆ V i ∩ V (n + 1) := singleton_subset_iff.2 ⟨hxi, hx.2⟩
          have e := congrArg (TopPair.singularCohomologyMap (overPairMap (Z := Z) π hx') r)
            (hτ i (n + 1))
          rw [← hc i hi] at e
          simp only [← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp] at e
          rw [map_sub]
          simp only [← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp]
          exact sub_eq_zero.2 e)
      refine ⟨d, fun i hi ↦ ?_⟩
      rcases hi.lt_or_eq with h | rfl
      · rw [← hc i (Nat.lt_succ_iff.1 h), ← hd₁, ← TopPair.singularCohomologyMap_comp_apply,
          overPairMap_comp]
      · exact hd₂
  obtain ⟨c₀, hc₀⟩ := key 0
  have hinj {u v : (overPair π Z (W 0)).singularCohomology kk k kk r}
      (h : TopPair.singularCohomologyMap (overPairMap π (hVW le_rfl)) r u =
        TopPair.singularCohomologyMap (overPairMap π (hVW le_rfl)) r v) : u = v := by
    have h0 : W 0 ⊆ V 0 := iUnion₂_subset fun i hi ↦ by rw [Nat.le_zero.1 hi]
    have e := congrArg (TopPair.singularCohomologyMap (overPairMap (Z := Z) π h0) r) h
    simp only [← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp, overPairMap_refl,
      TopPair.singularCohomologyMap_id] at e
    exact e
  obtain ⟨v, hv⟩ := exists_singularCohomology_of_forall_stage π hW (fun K hK ↦ by
    have hK' : IsCompact (π '' K) := hK.image π.hom.continuous
    obtain ⟨n, hn⟩ := hK'.elim_directed_cover W hWo (fun y _ ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hV ▸ mem_univ y)
      exact mem_iUnion.2 ⟨i, hVW le_rfl hi⟩) hW.directed_le
    exact ⟨n, fun x hx ↦ hn (mem_image_of_mem _ hx)⟩) c₀ (fun j ↦ by
      obtain ⟨c, hc⟩ := key j
      refine ⟨c, hinj ?_⟩
      rw [← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp, hc 0 (Nat.zero_le j),
        hc₀ 0 le_rfl])
  refine ⟨v, ?_⟩
  rw [← hc₀ 0 le_rfl, ← hv, ← TopPair.singularCohomologyMap_comp_apply,
    ofInclusionMap_inclusion_comp_restrictPreimagePairMap (h := hVW le_rfl)]

end Glue

end TopComb.BorelDimension
