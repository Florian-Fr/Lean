module

public import TopComb.LengthStructures.Constructions
public import TopComb.MetricGluing.Family

/-!
# Gluing length structures

Let the topological space `X` be covered by open sets `U i`, and let each `U i` have a length
structure `L i`. Suppose that these length structures agree on the paths in the intersections. Then
there is one length structure on `X` that restricts to all `L i`. A path in `X` is admissible for it
if it is a concatenation of finitely many paths that are admissible for some of the `L i`, and its
length is the sum of the lengths of the pieces.

* `IsGluingData U L`: the length structures `L i` agree.
* `glue h hU`: the glued length structure.
* `restrictsTo_glue`, `RestrictsTo.agree_glue`: it restricts to all `L i`, and it is the only one.
* `pathEDist_glue_ne_top`: its distance is finite if `X` is connected and the distances of all `L i`
  are finite.
* `isCompatible_glue`: it is compatible with the topology if all `L i` are and `X` is regular.
* `pathEDist_glue_eq_familyEDist`: its distance is the largest semi-metric below the distances of
  the `L i`. So the two descriptions of a space that is glued from open pieces give the same metric.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Lemma 3.1.1.
-/

@[expose] public section

open Set Filter Topology TauCeti TopComb.LengthStructures TopComb.LengthStructures.LengthStructure
open scoped ENNReal

namespace TopComb.MetricGluing

variable {X ι : Type*} [TopologicalSpace X] {U : ι → Set X} {L : ∀ i, LengthStructure (U i)}
  {γ γ' : ℝ → X} {a b c d : ℝ} {ℓ ℓ' : ℝ≥0∞} {i j : ι}

/-- Two length structures **agree** if they have the same admissible paths, with the same lengths.
-/
def Agree (L L' : LengthStructure X) : Prop :=
  ∀ γ a b, (L.Adm γ a b ↔ L'.Adm γ a b) ∧ (L.Adm γ a b → L.len γ a b = L'.len γ a b)

/-- The length structure `L` on `X` **restricts to** the length structures `L i` on the sets `U i`:
the length structure that `L` induces on `U i` agrees with `L i`. -/
def RestrictsTo (L₀ : LengthStructure X) (L : ∀ i, LengthStructure (U i)) : Prop :=
  ∀ i, Agree (L₀.comap ((↑) : U i → X)) (L i)

/-- The length structures `L i` on the sets `U i` **agree on the intersections**: a path in the
intersection of `U i` and `U j` that is admissible for `L i` is admissible for `L j`, with the same
length. -/
def IsGluingData (L : ∀ i, LengthStructure (U i)) : Prop :=
  ∀ i j (δ : ℝ → U i) (δ' : ℝ → U j) (a b : ℝ),
    EqOn (fun t => (δ t : X)) (fun t => δ' t) (Icc a b) →
    (L i).Adm δ a b → (L j).Adm δ' a b ∧ (L i).len δ a b = (L j).len δ' a b

theorem Agree.pathEDist_eq {L L' : LengthStructure X} (h : Agree L L') (x y : X) :
    L.pathEDist x y = L'.pathEDist x y := by
  refine le_antisymm ?_ ?_
  · refine le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_
    rw [← (h γ a b).2 ((h γ a b).1.2 hγ), ← hx, ← hy]
    exact pathEDist_le_len ((h γ a b).1.2 hγ)
  · refine le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_
    rw [(h γ a b).2 hγ, ← hx, ← hy]
    exact pathEDist_le_len ((h γ a b).1.1 hγ)

/-- Length structures that are restrictions of one length structure agree on the intersections. -/
theorem RestrictsTo.isGluingData {L₀ : LengthStructure X} (h : RestrictsTo L₀ L) :
    IsGluingData L := by
  intro i j δ δ' a b he hδ
  obtain ⟨h1, h2⟩ := h i δ a b
  obtain ⟨h3, h4⟩ := h j δ' a b
  have hadm := h1.2 hδ
  have hadm' : (L₀.comap ((↑) : U j → X)).Adm δ' a b :=
    ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((L₀.continuousOn_of_adm hadm.2).congr he.symm), L₀.adm_congr hadm.2 he⟩
  exact ⟨h3.1 hadm', (h2 hadm).symm.trans ((L₀.len_congr hadm.2 he).trans (h4 hadm'))⟩

/-! ### Concatenations of admissible pieces -/

/-- The path `γ` on `[a, b]` is a finite concatenation of admissible paths in the sets `U i`, whose
lengths add up to `ℓ`. -/
inductive HasGluedLength (L : ∀ i, LengthStructure (U i)) : (ℝ → X) → ℝ → ℝ → ℝ≥0∞ → Prop
  | piece {i : ι} {δ : ℝ → U i} {γ : ℝ → X} {a b : ℝ} (hδ : (L i).Adm δ a b)
      (h : EqOn (fun t => (δ t : X)) γ (Icc a b)) : HasGluedLength L γ a b ((L i).len δ a b)
  | concat {γ : ℝ → X} {a b c : ℝ} {ℓ ℓ' : ℝ≥0∞} (h : HasGluedLength L γ a b ℓ)
      (h' : HasGluedLength L γ b c ℓ') : HasGluedLength L γ a c (ℓ + ℓ')

namespace HasGluedLength

theorem le (h : HasGluedLength L γ a b ℓ) : a ≤ b := by
  induction h with
  | piece hδ h => exact (L _).le_of_adm hδ
  | concat _ _ h1 h2 => exact h1.trans h2

theorem congr (h : HasGluedLength L γ a b ℓ) (he : EqOn γ γ' (Icc a b)) :
    HasGluedLength L γ' a b ℓ := by
  induction h with
  | piece hδ h => exact piece hδ (h.trans he)
  | concat h h' ih ih' =>
    exact concat (ih (he.mono (Icc_subset_Icc_right h'.le)))
      (ih' (he.mono (Icc_subset_Icc_left h.le)))

theorem continuousOn (h : HasGluedLength L γ a b ℓ) : ContinuousOn γ (Icc a b) := by
  induction h with
  | piece hδ h =>
    exact (continuous_subtype_val.comp_continuousOn ((L _).continuousOn_of_adm hδ)).congr h.symm
  | concat h h' ih ih' =>
    rw [← Icc_union_Icc_eq_Icc h.le h'.le]
    exact ih.union_of_isClosed ih' isClosed_Icc isClosed_Icc

theorem split (h : HasGluedLength L γ a b ℓ) (hac : a ≤ c) (hcb : c ≤ b) :
    ∃ ℓ₁ ℓ₂, HasGluedLength L γ a c ℓ₁ ∧ HasGluedLength L γ c b ℓ₂ ∧ ℓ₁ + ℓ₂ = ℓ := by
  induction h with
  | piece hδ h =>
    exact ⟨_, _, piece ((L _).adm_mono hδ le_rfl hac hcb) (h.mono (Icc_subset_Icc_right hcb)),
      piece ((L _).adm_mono hδ hac hcb le_rfl) (h.mono (Icc_subset_Icc_left hac)),
      (L _).len_add_len hδ hac hcb⟩
  | @concat γ a m b ℓ ℓ' h h' ih ih' =>
    rcases le_total c m with hcm | hmc
    · obtain ⟨ℓ₁, ℓ₂, h1, h2, rfl⟩ := ih hac hcm
      exact ⟨ℓ₁, ℓ₂ + ℓ', h1, h2.concat h', (add_assoc _ _ _).symm⟩
    · obtain ⟨ℓ₁, ℓ₂, h1, h2, rfl⟩ := ih' hmc hcb
      exact ⟨ℓ + ℓ₁, ℓ₂, h.concat h1, h2, add_assoc _ _ _⟩

/-- A concatenation of pieces that runs in one of the sets is an admissible path in this set. -/
theorem adm_and_len_eq (hL : IsGluingData L) (h : HasGluedLength L γ a b ℓ) {δ : ℝ → U i}
    (hδ : EqOn (fun t => (δ t : X)) γ (Icc a b)) : (L i).Adm δ a b ∧ (L i).len δ a b = ℓ := by
  induction h with
  | piece hδ' h =>
    obtain ⟨h1, h2⟩ := hL _ i _ δ _ _ (h.trans hδ.symm) hδ'
    exact ⟨h1, h2.symm⟩
  | concat h h' ih ih' =>
    obtain ⟨h1, h2⟩ := ih (hδ.mono (Icc_subset_Icc_right h'.le))
    obtain ⟨h3, h4⟩ := ih' (hδ.mono (Icc_subset_Icc_left h.le))
    have h5 := (L i).adm_trans h1 h3
    exact ⟨h5, by rw [← (L i).len_add_len h5 h.le h'.le, h2, h4]⟩

/-- The length does not depend on the decomposition into pieces. -/
theorem unique (hL : IsGluingData L) (h : HasGluedLength L γ a b ℓ)
    (h' : HasGluedLength L γ a b ℓ') : ℓ = ℓ' := by
  induction h generalizing ℓ' with
  | piece hδ h => exact (h'.adm_and_len_eq hL h).2
  | concat h₁ h₂ ih₁ ih₂ =>
    obtain ⟨ℓ₁, ℓ₂, h3, h4, rfl⟩ := h'.split h₁.le h₂.le
    rw [ih₁ h3, ih₂ h4]

theorem comp_affine {α β : ℝ} (hα : 0 < α) (h : HasGluedLength L γ a b ℓ) (hc : α * c + β = a)
    (hd : α * d + β = b) : HasGluedLength L (fun t => γ (α * t + β)) c d ℓ := by
  induction h generalizing c d with
  | @piece i δ γ a b hδ h =>
    subst hc hd
    rw [← (L i).len_comp_affine hα hδ]
    refine piece ((L i).adm_comp_affine hα hδ) fun t ht => h ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left ht.1 hα.le
      gcongr
    · have := mul_le_mul_of_nonneg_left ht.2 hα.le
      gcongr
  | @concat γ a m b ℓ ℓ' h h' ih ih' =>
    have hm : α * ((m - β) / α) + β = m := by field_simp; ring
    exact (ih hc hm).concat (ih' hm hd)

theorem comp_neg (h : HasGluedLength L γ a b ℓ) (hc : -c = b) (hd : -d = a) :
    HasGluedLength L (fun t => γ (-t)) c d ℓ := by
  induction h generalizing c d with
  | @piece i δ γ a b hδ h =>
    subst hc hd
    rw [← (L i).len_comp_neg hδ]
    exact piece ((L i).adm_comp_neg hδ) fun t ht => h ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  | @concat γ a m b ℓ ℓ' h h' ih ih' =>
    rw [add_comm]
    exact (ih' hc (neg_neg m)).concat (ih (neg_neg m) hd)

/-- Let `P` be a class of paths that contains all parts of the continuous path `γ`, and suppose that
the parts of `γ` in `P` that run in one of the open sets `U i` are admissible for `L i`. Then `γ` is
a finite concatenation of admissible pieces. -/
theorem exists_of_cover {P : (ℝ → X) → ℝ → ℝ → Prop} (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hP : ∀ c d, a ≤ c → c ≤ d → d ≤ b → P γ c d)
    (h : ∀ i (δ : ℝ → U i) c d, c ≤ d → EqOn (fun t => (δ t : X)) γ (Icc c d) → P γ c d →
      (L i).Adm δ c d) : ∃ ℓ, HasGluedLength L γ a b ℓ := by
  have hopen (i : ι) : IsOpen {t : Icc a b | γ t ∈ U i} :=
    (hU i).preimage (continuousOn_iff_continuous_domRestrict.1 hγ)
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hopen
    fun t _ => by simpa using (hcover ▸ mem_univ (γ t) : γ t ∈ ⋃ i, U i)
  have key (m : ℕ) : ∃ ℓ, HasGluedLength L γ a (t m) ℓ := by
    have hp (m : ℕ) : ∃ ℓ, HasGluedLength L γ (t m) (t (m + 1)) ℓ := by
      obtain ⟨i, hi⟩ := ht m
      have hle : (t m : ℝ) ≤ t (m + 1) := htm m.le_succ
      have hmem (s : ℝ) (hs : s ∈ Icc (t m : ℝ) (t (m + 1))) : γ s ∈ U i :=
        hi (a := ⟨s, (t m).2.1.trans hs.1, hs.2.trans (t (m + 1)).2.2⟩) ⟨hs.1, hs.2⟩
      have : Nonempty (U i) := ⟨⟨_, hmem _ (left_mem_Icc.2 hle)⟩⟩
      classical
      let δ : ℝ → U i := fun s => if h : γ s ∈ U i then ⟨γ s, h⟩ else Classical.arbitrary _
      have hδ : EqOn (fun t => (δ t : X)) γ (Icc (t m) (t (m + 1))) := fun s hs => by
        simp only [δ, dite_eq_left (hmem s hs)]
      exact ⟨_, piece (h i δ _ _ hle hδ (hP _ _ (t m).2.1 hle (t (m + 1)).2.2)) hδ⟩
    induction m with
    | zero =>
      obtain ⟨ℓ, hℓ⟩ := hp 0
      obtain ⟨ℓ₁, -, h1, -⟩ := hℓ.split le_rfl hℓ.le
      rw [ht0] at h1 ⊢
      exact ⟨ℓ₁, h1⟩
    | succ m ih =>
      obtain ⟨ℓ, hℓ⟩ := ih
      obtain ⟨ℓ', hℓ'⟩ := hp m
      exact ⟨ℓ + ℓ', hℓ.concat hℓ'⟩
  have h1 := key n
  rwa [hn n le_rfl] at h1

end HasGluedLength

/-! ### The glued length structure -/

open scoped Classical in
/-- The glued length of a path: the sum of the lengths of the pieces if the path is a concatenation
of admissible pieces, and `∞` otherwise. -/
noncomputable def gluedLen (L : ∀ i, LengthStructure (U i)) (γ : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  if h : ∃ ℓ, HasGluedLength L γ a b ℓ then h.choose else ∞

theorem HasGluedLength.gluedLen_eq (hL : IsGluingData L) (h : HasGluedLength L γ a b ℓ) :
    gluedLen L γ a b = ℓ := by
  have h' : ∃ ℓ, HasGluedLength L γ a b ℓ := ⟨ℓ, h⟩
  rw [gluedLen, dite_eq_left h']
  exact h'.choose_spec.unique hL h

/-- **Gluing length structures** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Lemma 3.1.1). Let the sets `U i` cover `X`, and let the length structures `L i` on `U i` agree
on the intersections. In the *glued length structure* the admissible paths are the finite
concatenations of paths that are admissible for some `L i`, and the length is the sum of the lengths
of the pieces. -/
noncomputable def glue (hL : IsGluingData L) (hcover : ⋃ i, U i = univ) : LengthStructure X where
  Adm γ a b := ∃ ℓ, HasGluedLength L γ a b ℓ
  len := gluedLen L
  le_of_adm h := h.choose_spec.le
  continuousOn_of_adm h := h.choose_spec.continuousOn
  adm_congr h he := h.imp fun _ h => h.congr he
  len_congr := by
    rintro γ δ a b ⟨ℓ, h⟩ he
    rw [h.gluedLen_eq hL, (h.congr he).gluedLen_eq hL]
  adm_const x a b hab := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x : x ∈ ⋃ i, U i)
    exact ⟨_, .piece ((L i).adm_const ⟨x, hi⟩ hab) fun _ _ => rfl⟩
  len_const x a b hab := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x : x ∈ ⋃ i, U i)
    have h : HasGluedLength L (fun _ => x) a b _ :=
      .piece ((L i).adm_const ⟨x, hi⟩ hab) fun _ _ => rfl
    rw [h.gluedLen_eq hL, (L i).len_const _ hab]
  adm_mono := by
    rintro γ a b c d ⟨ℓ, h⟩ hac hcd hdb
    obtain ⟨-, ℓ₁, -, h1, -⟩ := h.split hac (hcd.trans hdb)
    obtain ⟨ℓ₂, -, h2, -⟩ := h1.split hcd hdb
    exact ⟨ℓ₂, h2⟩
  adm_trans := by
    rintro γ a b c ⟨ℓ, h⟩ ⟨ℓ', h'⟩
    exact ⟨_, h.concat h'⟩
  adm_comp_affine := by
    rintro γ α β c d hα ⟨ℓ, h⟩
    exact ⟨ℓ, h.comp_affine hα rfl rfl⟩
  adm_comp_neg := by
    rintro γ c d ⟨ℓ, h⟩
    exact ⟨ℓ, h.comp_neg rfl rfl⟩
  len_add_len := by
    rintro γ a b c ⟨ℓ, h⟩ hab hbc
    obtain ⟨ℓ₁, ℓ₂, h1, h2, rfl⟩ := h.split hab hbc
    rw [h1.gluedLen_eq hL, h2.gluedLen_eq hL, h.gluedLen_eq hL]
  continuousOn_len := by
    rintro γ a b ⟨ℓ, h⟩ hfin
    rw [h.gluedLen_eq hL] at hfin
    induction h with
    | @piece i δ γ a b hδ he =>
      refine ((L i).continuousOn_len hδ hfin).congr fun t ht => ?_
      exact (HasGluedLength.piece ((L i).adm_mono hδ le_rfl ht.1 ht.2)
        (he.mono (Icc_subset_Icc_right ht.2))).gluedLen_eq hL
    | @concat γ a m b ℓ ℓ' h h' ih ih' =>
      rw [ENNReal.add_ne_top] at hfin
      rw [← Icc_union_Icc_eq_Icc h.le h'.le]
      refine (ih hfin.1).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      have h1 : ContinuousOn (fun t => ℓ + gluedLen L γ m t) (Icc m b) :=
        continuousOn_const.add (ih' hfin.2)
      refine h1.congr fun t ht => ?_
      obtain ⟨ℓ₁, -, h2, -⟩ := h'.split ht.1 ht.2
      exact ((h.concat h2).gluedLen_eq hL).trans (congrArg (ℓ + ·) (h2.gluedLen_eq hL).symm)
  len_comp_affine := by
    rintro γ α β c d hα ⟨ℓ, h⟩
    rw [h.gluedLen_eq hL, (h.comp_affine hα rfl rfl).gluedLen_eq hL]
  len_comp_neg := by
    rintro γ c d ⟨ℓ, h⟩
    rw [h.gluedLen_eq hL, (h.comp_neg rfl rfl).gluedLen_eq hL]

variable {hL : IsGluingData L} {hcover : ⋃ i, U i = univ}

theorem glue_adm_iff : (glue hL hcover).Adm γ a b ↔ ∃ ℓ, HasGluedLength L γ a b ℓ := Iff.rfl

theorem HasGluedLength.len_glue (h : HasGluedLength L γ a b ℓ) :
    (glue hL hcover).len γ a b = ℓ := h.gluedLen_eq hL

/-- An admissible path in one of the sets `U i` is admissible in the glued length structure. -/
theorem glue_adm_coe {δ : ℝ → U i} (hδ : (L i).Adm δ a b) :
    (glue hL hcover).Adm (fun t => (δ t : X)) a b := ⟨_, .piece hδ fun _ _ => rfl⟩

theorem glue_len_coe {δ : ℝ → U i} (hδ : (L i).Adm δ a b) :
    (glue hL hcover).len (fun t => (δ t : X)) a b = (L i).len δ a b :=
  HasGluedLength.len_glue (.piece hδ fun _ _ => rfl)

/-- The glued length structure restricts to the given ones. -/
theorem restrictsTo_glue (hL : IsGluingData L) (hcover : ⋃ i, U i = univ) :
    RestrictsTo (glue hL hcover) L := by
  intro i δ a b
  have h1 (h : ((glue hL hcover).comap ((↑) : U i → X)).Adm δ a b) :
      (L i).Adm δ a b ∧ ((glue hL hcover).comap ((↑) : U i → X)).len δ a b = (L i).len δ a b := by
    obtain ⟨-, ℓ, hℓ⟩ := h
    obtain ⟨h1, h2⟩ := hℓ.adm_and_len_eq hL (i := i) (δ := δ) fun _ _ => rfl
    exact ⟨h1, (hℓ.len_glue (hL := hL) (hcover := hcover)).trans h2.symm⟩
  exact ⟨⟨fun h => (h1 h).1, fun h => ⟨(L i).continuousOn_of_adm h, glue_adm_coe h⟩⟩,
    fun h => (h1 h).2⟩

/-- **Uniqueness of the glued length structure.** If the sets `U i` are open, then every length
structure on `X` that restricts to all `L i` agrees with the glued one. -/
theorem RestrictsTo.agree_glue (hU : ∀ i, IsOpen (U i)) {L₀ : LengthStructure X}
    (h : RestrictsTo L₀ L) : Agree L₀ (glue hL hcover) := by
  have h1 {γ : ℝ → X} {a b : ℝ} {ℓ : ℝ≥0∞} (hℓ : HasGluedLength L γ a b ℓ) :
      L₀.Adm γ a b ∧ L₀.len γ a b = ℓ := by
    induction hℓ with
    | @piece i δ γ a b hδ he =>
      obtain ⟨h1, h2⟩ := h i δ a b
      have h3 := h1.2 hδ
      exact ⟨L₀.adm_congr h3.2 he, (L₀.len_congr h3.2 he).symm.trans (h2 h3)⟩
    | concat h h' ih ih' =>
      have h5 := L₀.adm_trans ih.1 ih'.1
      exact ⟨h5, by rw [← L₀.len_add_len h5 h.le h'.le, ih.2, ih'.2]⟩
  intro γ a b
  have h2 (hγ : L₀.Adm γ a b) : ∃ ℓ, HasGluedLength L γ a b ℓ := by
    refine HasGluedLength.exists_of_cover (P := L₀.Adm) hU hcover (L₀.le_of_adm hγ)
      (L₀.continuousOn_of_adm hγ) (fun c d hac hcd hdb => L₀.adm_mono hγ hac hcd hdb)
      fun i δ c d hcd he hP => ((h i δ c d).1).1 ⟨?_, L₀.adm_congr hP he.symm⟩
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((L₀.continuousOn_of_adm hP).congr he)
  refine ⟨⟨h2, fun ⟨ℓ, hℓ⟩ => (h1 hℓ).1⟩, fun hγ => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := h2 hγ
  rw [(h1 hℓ).2, hℓ.len_glue]

/-! ### The distance -/

theorem pathEDist_glue_coe_le (i : ι) (x y : U i) :
    (glue hL hcover).pathEDist x y ≤ (L i).pathEDist x y := by
  refine le_pathEDist_iff.2 fun δ a b hδ hx hy => ?_
  have h := pathEDist_le_len (glue_adm_coe (hL := hL) (hcover := hcover) hδ)
  rw [glue_len_coe hδ] at h
  subst hx hy
  exact h

/-- **The distance of the glued length structure** is the largest semi-metric on `X` that is on each
set `U i` at most the distance of `L i`. -/
theorem pathEDist_glue_eq_familyEDist (x y : X) : (glue hL hcover).pathEDist x y =
    familyEDist (fun i (p : (L i).Space) => ((L i).toSpace.symm p : X)) x y := by
  refine le_antisymm ?_ ?_
  · exact le_familyEDist (pathEDist_self _) (pathEDist_comm _) (pathEDist_triangle _)
      (fun i p q => pathEDist_glue_coe_le i _ _) x y
  · refine le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_
    obtain ⟨ℓ, hℓ⟩ := hγ
    rw [hℓ.len_glue, ← hx, ← hy]
    clear hx hy
    induction hℓ with
    | @piece i δ γ a b hδ he =>
      have hab := (L i).le_of_adm hδ
      rw [← he (left_mem_Icc.2 hab), ← he (right_mem_Icc.2 hab)]
      exact (familyEDist_map_le (fun i (p : (L i).Space) => ((L i).toSpace.symm p : X)) i
        ((L i).toSpace (δ a)) ((L i).toSpace (δ b))).trans (pathEDist_le_len hδ)
    | concat _ _ ih ih' => exact (chainEDist_triangle _ _ _ _).trans (add_le_add ih ih')

/-- **Finite distances** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Lemma 3.1.1). If `X` is connected, the sets `U i` are open and the distances of all `L i` are
finite, then the distance of the glued length structure is finite. -/
theorem pathEDist_glue_ne_top [PreconnectedSpace X] (hU : ∀ i, IsOpen (U i))
    (hfin : ∀ i (x y : U i), (L i).pathEDist x y ≠ ∞) (x y : X) :
    (glue hL hcover).pathEDist x y ≠ ∞ := by
  rw [pathEDist_glue_eq_familyEDist]
  have hrange (i : ι) : range (fun p : (L i).Space => ((L i).toSpace.symm p : X)) = U i := by
    ext z
    exact ⟨by rintro ⟨p, rfl⟩; exact ((L i).toSpace.symm p).2,
      fun hz => ⟨(L i).toSpace ⟨z, hz⟩, rfl⟩⟩
  exact familyEDist_ne_top (fun i => (hrange i).symm ▸ hU i) (by simp only [hrange, hcover])
    (fun i p q => hfin i _ _) x y

/-- **Compatibility with the topology.** If `X` is a regular space, the sets `U i` are open and all
`L i` are compatible with the topology, then so is the glued length structure. -/
theorem isCompatible_glue [RegularSpace X] (hU : ∀ i, IsOpen (U i))
    (hcomp : ∀ i, (L i).IsCompatible) : (glue hL hcover).IsCompatible := by
  intro x V hV
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x : x ∈ ⋃ i, U i)
  obtain ⟨C, hC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset (inter_mem hV ((hU i).mem_nhds hi))
  obtain ⟨ε, hε, h⟩ := hcomp i ⟨x, hi⟩ ((↑) ⁻¹' interior C)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hC))
  refine ⟨ε, hε, fun γ a b hγ hx hb => ?_⟩
  -- Cut the path at its first point outside the interior of `C`.
  have hab := (glue hL hcover).le_of_adm hγ
  have hcont := (glue hL hcover).continuousOn_of_adm hγ
  set S : Set ℝ := Icc a b ∩ γ ⁻¹' (interior C)ᶜ
  have hS : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc
    isOpen_interior.isClosed_compl
  have hSne : S.Nonempty := ⟨b, right_mem_Icc.2 hab, fun h => hb (hCV (interior_subset h)).1⟩
  have hSb : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set s := sInf S
  have hs : s ∈ S := hS.csInf_mem hSne hSb
  have hlt (t : ℝ) (ht : t ∈ Ico a s) : γ t ∈ interior C := by
    by_contra hcon
    exact (csInf_le hSb ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, hcon⟩).not_gt ht.2
  have has : a < s := lt_of_le_of_ne hs.1.1 fun he => hs.2 (by
    rw [← he, hx]; exact mem_interior_iff_mem_nhds.2 hC)
  have hmem : MapsTo γ (Icc a s) C := by
    have h1 : MapsTo γ (closure (Ico a s)) (closure (interior C)) :=
      MapsTo.closure_of_continuousOn hlt
        (hcont.mono (by rw [closure_Ico has.ne]; exact Icc_subset_Icc_right hs.1.2))
    rw [closure_Ico has.ne] at h1
    exact h1.mono_right (closure_minimal interior_subset hCc)
  classical
  let δ : ℝ → U i := fun t => if ht : γ t ∈ U i then ⟨γ t, ht⟩ else ⟨x, hi⟩
  have hδ : EqOn (fun t => (δ t : X)) γ (Icc a s) := fun t ht => by
    simp only [δ, dite_eq_left (hCV (hmem ht)).2]
  obtain ⟨ℓ, hℓ⟩ := (glue hL hcover).adm_mono hγ le_rfl hs.1.1 hs.1.2
  obtain ⟨h1, h2⟩ := hℓ.adm_and_len_eq hL hδ
  refine le_trans ?_ (len_mono hγ le_rfl hs.1.1 hs.1.2)
  rw [hℓ.len_glue, ← h2]
  refine h δ a s h1 (Subtype.ext ((hδ (left_mem_Icc.2 has.le)).trans hx)) fun hcon => hs.2 ?_
  rw [← hδ (right_mem_Icc.2 has.le)]
  exact hcon

end TopComb.MetricGluing
