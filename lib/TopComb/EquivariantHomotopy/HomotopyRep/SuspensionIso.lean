module

public import TopComb.EquivariantHomotopy.HomotopyRep.ConeCohomology

/-!
# The suspension isomorphism for cones

For every space `X` there is an isomorphism `H^k(CX, X) ≃ H^{k+1}(CΣX, ΣX)`, where `ΣX` is the
join of `X` with the two-point space, and it is natural in `X`. It is the composite of the
excision isomorphism from `(CX, X)` to `(ΣX, C₋X)` and the connecting isomorphism of the
triple `(CΣX, ΣX, C₋X)`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti Limits
open scoped unitInterval

universe u w v

namespace TopComb.ConeCohomology

open PairJoin

variable {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']

section Excision

variable (X)

/-- The collar of the base of the cone. -/
def collar : Set (PairJoin X Unit) := {p | (1 / 2 : ℝ) < p.wt}

/-- The lower cone of the suspension with a collar in the upper cone. -/
def lowerCollar : Set (PairJoin X Bool) := {p | ∀ h, p.snd h = false ∨ (1 / 2 : ℝ) < p.wt}

/-- The inclusion of the cone as the upper cone of the suspension. -/
def upper : C(PairJoin X Unit, PairJoin X Bool) :=
  map (ContinuousMap.id X) (ContinuousMap.const Unit true)

theorem isEmbedding_upper : IsEmbedding (upper X) :=
  Function.LeftInverse.isEmbedding
    (f := map (ContinuousMap.id X) (ContinuousMap.const Bool ())) (fun _ => rfl)
    (ContinuousMap.continuous _) (upper X).continuous

theorem isOpen_lowerCollar : IsOpen (lowerCollar X) := by
  have h : lowerCollar X = {p | ∃ h : p.wt < 1, p.snd h ∈ ({false} : Set Bool)} ∪
      {p | (1 / 2 : ℝ) < p.wt} := by
    ext p
    constructor
    · intro hp
      by_cases h : p.wt < 1
      · exact (hp h).imp (fun h' => ⟨h, h'⟩) id
      · right
        have h1 : p.wt = 1 := le_antisymm unitInterval.le_one' (not_lt.mp h)
        change (1 / 2 : ℝ) < p.wt
        rw [h1]
        norm_num
    · rintro (⟨_, h'⟩ | h) h''
      · exact .inl h'
      · exact .inr h
  rw [h]
  exact (isOpen_snd (isOpen_discrete _)).union (isOpen_lt continuous_const (by fun_prop))

/-- The inclusion of the base into its collar. -/
def inCollar : C(X, collar X) :=
  ⟨fun x => ⟨inFst X Unit x, show (1 / 2 : ℝ) < ((1 : I) : ℝ) by norm_num⟩,
    (inFst X Unit).continuous.subtype_mk _⟩

variable {X} in
omit [TopologicalSpace X] in
theorem collar_pos {p : PairJoin X Unit} (hp : p ∈ collar X) : 0 < p.wt :=
  show (0 : ℝ) < p.wt by linarith [show (1 / 2 : ℝ) < p.wt from hp]

/-- The projection of the collar to the base. -/
def ofCollar : C(collar X, X) :=
  ⟨fun p => p.1.fst (collar_pos p.2), fst_comp continuous_subtype_val _⟩

/-- The base is a deformation retract of its collar. -/
def collarEquiv : ContinuousMap.HomotopyEquiv X (collar X) where
  toFun := inCollar X
  invFun := ofCollar X
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := by
    have hle (t s : I) : (s : ℝ) ≤ (σ (t * σ s) : I) := by
      have h1 := mul_le_of_le_one_left (sub_nonneg.mpr s.2.2) t.2.2
      change (s : ℝ) ≤ 1 - (t : ℝ) * (1 - s)
      linarith
    let F : I × collar X → collar X := fun q =>
      ⟨⟨σ (q.1 * σ q.2.1.wt), fun _ => ofCollar X q.2, fun _ => ()⟩,
        lt_of_lt_of_le q.2.2 (hle q.1 q.2.1.wt)⟩
    have hF : Continuous F := by
      refine Continuous.subtype_mk (continuous_of (f := fun q : I × collar X =>
        (⟨σ (q.1 * σ q.2.1.wt), fun _ => ofCollar X q.2, fun _ => ()⟩ : PairJoin X Unit))
        (by fun_prop) ?_ continuous_const) _
      exact (ofCollar X).continuous.comp (_root_.continuous_snd.comp continuous_subtype_val)
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => F (σ q.1, q.2), by fun_prop⟩,
      fun p => ?_, fun p => ?_⟩⟩
    · exact Subtype.ext (PairJoin.ext (by simp [F]) (fun _ _ => rfl) fun _ _ => rfl)
    · exact Subtype.ext (PairJoin.ext (by simp [F, inCollar, inFst]) (fun _ _ => rfl)
        fun _ _ => rfl)

/-- The inclusion of `(CX, X)` into the cone relative to the collar. -/
def baseToCollar : conePair X ⟶ TopPair.ofSubset (X := TopCat.of (PairJoin X Unit)) (collar X) :=
  TopPair.ofHom (X := conePair X) (Y := TopPair.ofSubset (X := TopCat.of (PairJoin X Unit))
    (collar X)) (𝟙 _) (TopCat.ofHom (inCollar X)) rfl

/-- The inclusion of `(CX, X)` into the suspension relative to the lower cone. -/
def upperPair : conePair X ⟶
    TopPair.ofSubset (X := TopCat.of (PairJoin X Bool)) (coneAt X false) :=
  TopPair.ofHom (X := conePair X) (Y := TopPair.ofSubset (X := TopCat.of (PairJoin X Bool))
    (coneAt X false)) (TopCat.ofHom (upper X))
    (TopCat.ofHom ⟨fun x => ⟨inFst X Bool x, fun h => (lt_irrefl _ h).elim⟩,
      (inFst X Bool).continuous.subtype_mk _⟩) (by
      ext x
      exact PairJoin.ext rfl (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim)

theorem mapsTo_upper : MapsTo (TopCat.ofHom (upper X)) (collar X) (lowerCollar X) :=
  fun _ hp _ => .inr hp

/-- The expansion of the unit interval towards one. -/
def expand (r t : I) : I :=
  ⟨min 1 (t * (1 + r)), le_min zero_le_one (mul_nonneg t.2.1 (by linarith [r.2.1])),
    min_le_left _ _⟩

theorem le_expand (r t : I) : t ≤ expand r t :=
  show (t : ℝ) ≤ min 1 ((t : ℝ) * (1 + r)) from
    le_min t.2.2 (by nlinarith [t.2.1, r.2.1, mul_nonneg t.2.1 r.2.1])

theorem expand_pos {r t : I} (h : 0 < expand r t) : 0 < t :=
  unitInterval.pos_iff_ne_zero.mpr fun h0 => by
    have h1 : (0 : ℝ) < min 1 ((t : ℝ) * (1 + r)) := h
    simp [h0] at h1

open scoped Classical in
/-- The weight of the deformation of the upper cone. -/
def pushWt (q : I × PairJoin X Bool) : I :=
  if ∃ h, q.2.snd h = true then expand q.1 q.2.wt else q.2.wt

variable {X}

omit [TopologicalSpace X] in
theorem le_pushWt (q : I × PairJoin X Bool) : q.2.wt ≤ pushWt X q := by
  unfold pushWt
  split_ifs
  · exact le_expand _ _
  · exact le_rfl

omit [TopologicalSpace X] in
theorem pushWt_pos {q : I × PairJoin X Bool} (h : 0 < pushWt X q) : 0 < q.2.wt := by
  unfold pushWt at h
  split_ifs at h
  · exact expand_pos h
  · exact h

omit [TopologicalSpace X] in
theorem expand_one (r : I) : expand r 1 = 1 :=
  le_antisymm unitInterval.le_one' (le_expand r 1)

theorem isClosed_coneAt (b : Bool) : IsClosed (coneAt X b) := by
  rw [← isOpen_compl_iff]
  convert isOpen_snd (X := X) (isOpen_discrete ({b}ᶜ : Set Bool)) using 1
  ext p
  simp only [coneAt, mem_compl_iff, mem_ofPred_eq, mem_singleton_iff, not_forall]

theorem continuous_pushWt : Continuous (pushWt X) := by
  have hc (b : Bool) : IsClosed {q : I × PairJoin X Bool | q.2 ∈ coneAt X b} :=
    (isClosed_coneAt b).preimage _root_.continuous_snd
  have hu : {q : I × PairJoin X Bool | q.2 ∈ coneAt X true} ∪
      {q | q.2 ∈ coneAt X false} = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : ∃ h, q.2.snd h = true
    · exact .inl fun _ => h.choose_spec
    · exact .inr fun h' => by simpa using fun hb => h ⟨h', hb⟩
  rw [← continuousOn_univ, ← hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hc true) (hc false)
  · have h : Continuous fun q : I × PairJoin X Bool => expand q.1 q.2.wt := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    refine h.continuousOn.congr fun q hq => ?_
    unfold pushWt
    split_ifs with h
    · rfl
    · have h1 : q.2.wt = 1 := le_antisymm unitInterval.le_one'
        (not_lt.mp fun h' => h ⟨h', hq h'⟩)
      change q.2.wt = expand q.1 q.2.wt
      rw [h1, expand_one]
  · have h : Continuous fun q : I × PairJoin X Bool => q.2.wt := by fun_prop
    refine h.continuousOn.congr fun q hq => ?_
    unfold pushWt
    split_ifs with h
    · obtain ⟨h, ht⟩ := h
      rw [hq h] at ht
      cases ht
    · rfl

/-- The deformation of the suspension which pushes the collar to the lower cone. -/
def push : C(I × PairJoin X Bool, PairJoin X Bool) where
  toFun q := ⟨pushWt X q, fun h => q.2.fst (pushWt_pos h),
    fun h => q.2.snd (lt_of_le_of_lt (le_pushWt q) h)⟩
  continuous_toFun := continuous_of continuous_pushWt
    (fst_comp (_root_.continuous_snd.comp continuous_subtype_val) fun q => pushWt_pos q.2)
    (snd_comp (_root_.continuous_snd.comp continuous_subtype_val)
      fun q => lt_of_le_of_lt (le_pushWt q.1) q.2)

theorem push_zero (p : PairJoin X Bool) : push (0, p) = p := by
  refine PairJoin.ext ?_ (fun _ _ => rfl) fun _ _ => rfl
  change pushWt X (0, p) = p.wt
  unfold pushWt
  split_ifs
  · apply Subtype.ext
    change min 1 ((p.wt : ℝ) * (1 + 0)) = p.wt
    rw [add_zero, mul_one, min_eq_right p.wt.2.2]
  · rfl

theorem push_one_mem {p : PairJoin X Bool} (hp : p ∈ lowerCollar X) :
    push (1, p) ∈ coneAt X false := by
  intro h
  change pushWt X (1, p) < 1 at h
  change p.snd _ = false
  have h1 : p.wt < 1 := lt_of_le_of_lt (le_pushWt (1, p)) h
  rcases hp h1 with h2 | h2
  · exact h2
  · by_contra hb
    have h3 : pushWt X (1, p) = 1 := by
      unfold pushWt
      rw [ite_eq_left ⟨h1, Bool.eq_true_of_not_eq_false hb⟩]
      apply Subtype.ext
      change min 1 ((p.wt : ℝ) * (1 + 1)) = 1
      exact min_eq_left (by linarith)
    exact h.ne h3

theorem push_mem_coneAt {p : PairJoin X Bool} (hp : p ∈ coneAt X false) (r : I) :
    push (r, p) ∈ coneAt X false := fun _ => hp _

theorem push_mem_lowerCollar {p : PairJoin X Bool} (hp : p ∈ lowerCollar X) (r : I) :
    push (r, p) ∈ lowerCollar X := fun h =>
  (hp (lt_of_le_of_lt (le_pushWt (r, p)) h)).imp id fun h' =>
    lt_of_lt_of_le h' (show (p.wt : ℝ) ≤ pushWt X (r, p) from le_pushWt (r, p))

end Excision

section Iso

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

variable (X)

theorem coneAt_mapsTo : MapsTo (𝟙 (TopCat.of (PairJoin X Bool))) (coneAt X false)
    (lowerCollar X) := fun _ hp h => .inl (hp h)

theorem isIso_lower (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
    (TopPair.ofSubsetMap (𝟙 (TopCat.of (PairJoin X Bool))) (coneAt_mapsTo X)) n) := by
  let ρ : TopCat.of (PairJoin X Bool) ⟶ TopCat.of (PairJoin X Bool) :=
    TopCat.ofHom (push.comp ⟨fun p => (1, p), by fun_prop⟩)
  let H : (ContinuousMap.id (PairJoin X Bool)).Homotopy
      (push.comp ⟨fun p => (1, p), by fun_prop⟩) := ⟨push, push_zero, fun _ => rfl⟩
  exact TopPair.isIso_singularCohomologyMap_ofSubsetMap_id_of_homotopy (ρ := ρ) (coneAt_mapsTo X)
    H (fun r _ hp => push_mem_coneAt hp r) (fun r _ hp => push_mem_lowerCollar hp r)
    (fun _ hp => push_one_mem hp) R k M n

theorem isIso_baseToCollar (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := R) (k := k)
    (M := M) (baseToCollar X) n) := by
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m => ?_) (fun m => ?_) n
  · change IsIso (TopCat.singularCohomologyMap (𝟙 (TopCat.of (PairJoin X Unit))) m)
    rw [TopCat.singularCohomologyMap_id]
    infer_instance
  · exact (collarEquiv X).isIso_singularCohomologyMap R k M m

theorem isIso_excision (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := R) (k := k)
    (M := M) (TopPair.ofSubsetMap (TopCat.ofHom (upper X)) (mapsTo_upper X)) n) := by
  refine TopPair.isIso_singularCohomologyMap_of_open_cover _ ?_ ?_
    (fun b => bif b then {p : PairJoin X Bool | ∃ h : p.wt < 1, p.snd h ∈ ({true} : Set Bool)}
      else lowerCollar X : Bool → Set (PairJoin X Bool)) ?_ ?_ ?_ n
  · rw [TopPair.ofSubsetMap_fst]
    exact isEmbedding_upper X
  · intro (p : PairJoin X Unit) hp
    rw [TopPair.range_ofSubset_map, TopPair.ofSubsetMap_fst] at hp
    rw [TopPair.range_ofSubset_map]
    by_cases h : p.wt < 1
    · exact (hp h).resolve_left (by change ¬ true = false; decide)
    · have h1 : p.wt = 1 := le_antisymm unitInterval.le_one' (not_lt.mp h)
      change (1 / 2 : ℝ) < p.wt
      rw [h1]
      norm_num
  · rintro (_ | _)
    · exact isOpen_lowerCollar X
    · exact isOpen_snd (isOpen_discrete _)
  · refine eq_univ_of_forall fun (p : PairJoin X Bool) => mem_iUnion.mpr ?_
    by_cases h : ∃ h : p.wt < 1, p.snd h = true
    · exact ⟨true, h⟩
    · exact ⟨false, fun h' => .inl (by simpa using fun hb => h ⟨h', hb⟩)⟩
  · rintro (_ | _)
    · left
      rw [TopPair.range_ofSubset_map]
      exact subset_rfl
    · right
      rintro (p : PairJoin X Bool) ⟨h, hp⟩
      rw [TopPair.ofSubsetMap_fst]
      exact ⟨⟨p.wt, p.fst, fun _ => ()⟩, PairJoin.ext rfl (fun _ _ => rfl) fun _ _ => hp.symm⟩

theorem isIso_upperPair (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := R) (k := k)
    (M := M) (upperPair X) n) := by
  have h₁ := isIso_baseToCollar X R k M n
  have h₂ := isIso_excision X R k M n
  have h₃ := isIso_lower X R k M n
  have hw : upperPair X ≫ TopPair.ofSubsetMap (𝟙 (TopCat.of (PairJoin X Bool)))
        (coneAt_mapsTo X) = baseToCollar X ≫
      TopPair.ofSubsetMap (TopCat.ofHom (upper X)) (mapsTo_upper X) := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetMap_fst]
    rfl
  have h := congrArg (fun f => TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n) hw
  simp only [TopPair.singularCohomologyMap_comp] at h
  have h' : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (PairJoin X Bool))) (coneAt_mapsTo X)) n ≫
      TopPair.singularCohomologyMap (upperPair X) n) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
    (TopPair.ofSubsetMap (𝟙 (TopCat.of (PairJoin X Bool))) (coneAt_mapsTo X)) n) _

theorem homotopic_of_contractibleSpace {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [ContractibleSpace T] (f g : C(S, T)) : f.Homotopic g := by
  obtain ⟨y, hy⟩ := id_nullhomotopic T
  have h (f : C(S, T)) : f.Homotopic (ContinuousMap.const S y) :=
    hy.comp (ContinuousMap.Homotopic.refl f)
  exact (h f).trans (h g).symm

/-- The connecting map `H^n(ΣX, C₋X) → H^{n+1}(CΣX, ΣX)`. -/
def suspConnecting (n : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (PairJoin X Bool)) (coneAt X false)).singularCohomology
      R k M n ⟶ (conePair (PairJoin X Bool)).singularCohomology R k M (n + 1) :=
  connecting R k M (TopCat.ofHom (inFst (PairJoin X Bool) Unit)) isEmbedding_inFst
    (coneAt X false) n

theorem isIso_suspConnecting (n : ℕ) : IsIso (suspConnecting X R k M n) := by
  refine isIso_connecting R k M _ (fun m => ?_) n
  have : ContractibleSpace (coneAt X false) := contractibleSpace_coneAt false
  let f : C(coneAt X false, PairJoin (PairJoin X Bool) Unit) :=
    (inFst (PairJoin X Bool) Unit).comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨p⟩ : Nonempty (coneAt X false) := inferInstance
  let e : ContinuousMap.HomotopyEquiv (coneAt X false) (PairJoin (PairJoin X Bool) Unit) :=
    { toFun := f
      invFun := ContinuousMap.const _ p
      left_inv := homotopic_of_contractibleSpace _ _
      right_inv := homotopic_of_contractibleSpace _ _ }
  exact e.isIso_singularCohomologyMap R k M m

/-- **The suspension isomorphism** `H^n(CX, X) ≃ H^{n+1}(CΣX, ΣX)`. -/
def suspensionIso (n : ℕ) : (conePair X).singularCohomology R k M n ≅
    (conePair (PairJoin X Bool)).singularCohomology R k M (n + 1) :=
  have := isIso_upperPair X R k M n
  have := isIso_suspConnecting X R k M n
  (asIso (TopPair.singularCohomologyMap (upperPair X) n)).symm ≪≫ asIso (suspConnecting X R k M n)

variable {X}

/-- The suspension isomorphism is natural. -/
theorem suspensionIso_naturality (f : C(X, X')) (n : ℕ) :
    TopPair.singularCohomologyMap (coneMap f) n ≫ (suspensionIso X R k M n).hom =
      (suspensionIso X' R k M n).hom ≫
        TopPair.singularCohomologyMap (coneMap (map f (ContinuousMap.id Bool))) (n + 1) := by
  have := isIso_upperPair X R k M n
  have := isIso_upperPair X' R k M n
  have hm : MapsTo (TopCat.ofHom (map f (ContinuousMap.id Bool))) (coneAt X false)
      (coneAt X' false) := fun _ hp h => hp h
  have h₁ : upperPair X ≫ TopPair.ofSubsetMap (TopCat.ofHom (map f (ContinuousMap.id Bool))) hm =
      coneMap f ≫ upperPair X' := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
    rfl
  have h₂ := congrArg (fun f => TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n) h₁
  simp only [TopPair.singularCohomologyMap_comp] at h₂
  have h₃ : suspConnecting X' R k M n ≫
        TopPair.singularCohomologyMap (coneMap (map f (ContinuousMap.id Bool))) (n + 1) =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom (map f (ContinuousMap.id Bool))) hm) n ≫
        suspConnecting X R k M n :=
    connecting_naturality R k M isEmbedding_inFst isEmbedding_inFst _ _ hm _ n
  change _ ≫ inv (TopPair.singularCohomologyMap (upperPair X) n) ≫ suspConnecting X R k M n =
    (inv (TopPair.singularCohomologyMap (upperPair X') n) ≫ suspConnecting X' R k M n) ≫ _
  rw [Category.assoc, h₃, IsIso.eq_inv_comp, ← Category.assoc, ← h₂, Category.assoc,
    IsIso.hom_inv_id_assoc]

end Iso

end TopComb.ConeCohomology
