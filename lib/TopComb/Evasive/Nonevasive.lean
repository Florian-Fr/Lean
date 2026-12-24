module

public import TopComb.Nerve.ClosureCollapse
public import TopComb.Nerve.Gluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone

/-!
# Nonevasive simplicial complexes and NE-reductions

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.2, pp. 229–230.

Complexes are `PreAbstractSimplicialComplex`es: sets of nonempty finite sets closed under nonempty
subsets. The complex without nonempty simplices is `⊥`; it is not nonevasive. In `K ∖ {v}` and
`lk_K v`, written `deletion K {v}` and `link K {v}`, a point `v` that is not a vertex of `K` gives
`K` and `⊥`.

* `TopComb.IsNonevasive`: the least class of complexes that contains the points and every complex
  with a vertex `v` such that `K ∖ {v}` and `lk_K v` belong to the class. The recursion is
  `TopComb.isNonevasive_iff`, the induction principle `TopComb.IsNonevasive.induction`.
* `TopComb.IsEvasive`: finite, different from `⊥`, and not nonevasive.
* `TopComb.NEReducesTo`: finitely many removals of vertices with nonevasive links. A complex is
  nonevasive if and only if it NE-reduces to a point (`TopComb.isNonevasive_iff_exists_point`).
* `TopComb.IsNonevasive.of_isCone`: finite cones are nonevasive.
* `TopComb.IsNonevasive.join`, `TopComb.NEReducesTo.join`: joins with a finite complex.
* `TopComb.NEReducesTo.collapsesTo`, `TopComb.IsNonevasive.collapsible`: NE-reductions are
  collapses, and nonevasive complexes are collapsible; `TopComb.NEReducesTo.eulerChar_eq` and
  `TopComb.IsNonevasive.reducedEulerChar_eq_zero` are the consequences for Euler characteristics.
* `TopComb.IsNonevasive.map_iff_of_injective`, `TopComb.NEReducesTo.map_of_injOn`: relabelling.
* `TopComb.NEReducesTo.eq_fullSub`: an NE-reduction leaves a full subcomplex;
  `TopComb.neReducesTo_fullSub_of_exists` is the corresponding criterion.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve

namespace TopComb

variable {ι : Type*}

/-! ### Definitions -/

open Classical in
/-- **Nonevasive complexes.** A point is nonevasive, and a complex `K` is nonevasive if there is a
vertex `v` such that both `K ∖ {v}` and the link of `v` in `K` are nonevasive. (The link of a `v`
that is not a vertex is `⊥`, which is not nonevasive.) Nonevasive complexes are finite and
nonempty. -/
inductive IsNonevasive : PreAbstractSimplicialComplex ι → Prop
  /-- A point is nonevasive. -/
  | point (v : ι) : IsNonevasive (point v)
  /-- The recursive step: a vertex whose deletion and link are nonevasive. -/
  | step {K : PreAbstractSimplicialComplex ι} (v : ι) (hdel : IsNonevasive (deletion K {v}))
      (hlink : IsNonevasive (link K {v})) : IsNonevasive K

/-- A complex is **evasive** if it is finite, nonempty and not nonevasive. -/
def IsEvasive (K : PreAbstractSimplicialComplex ι) : Prop :=
  K.faces.Finite ∧ K ≠ ⊥ ∧ ¬ IsNonevasive K

open Classical in
/-- One step of an NE-reduction: the removal of a vertex with nonevasive link. -/
def ElementaryNEReducesTo (K L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ v : ι, IsNonevasive (link K {v}) ∧ L = deletion K {v}

/-- **NE-reduction.** `K` NE-reduces to `L` if `L` is obtained from `K` by finitely many removals
of vertices, each with nonevasive link in the complex from which it is removed. -/
def NEReducesTo (K L : PreAbstractSimplicialComplex ι) : Prop :=
  Relation.ReflTransGen ElementaryNEReducesTo K L

section Basic

variable [DecidableEq ι] {K L M : PreAbstractSimplicialComplex ι}

theorem IsNonevasive.of_deletion_link {v : ι} (hdel : IsNonevasive (deletion K {v}))
    (hlink : IsNonevasive (link K {v})) : IsNonevasive K := by
  refine .step v hdel ?_
  convert hlink

/-- Induction over nonevasive complexes. -/
@[elab_as_elim]
theorem IsNonevasive.induction
    {motive : ∀ K : PreAbstractSimplicialComplex ι, IsNonevasive K → Prop}
    (point : ∀ v, motive (PreAbstractSimplicialComplex.point v) (.point v))
    (step : ∀ (K : PreAbstractSimplicialComplex ι) (v : ι)
      (hdel : IsNonevasive (deletion K {v})) (hlink : IsNonevasive (link K {v})),
      motive _ hdel → motive _ hlink → motive K (.of_deletion_link hdel hlink))
    {K : PreAbstractSimplicialComplex ι} (h : IsNonevasive K) : motive K h := by
  induction h with
  | point v => exact point v
  | @step K v hdel hlink ih₁ ih₂ =>
    have e : @link ι (fun a b => Classical.propDecidable (a = b)) K {v} = link K {v} := by
      congr!
    exact step K v hdel (e ▸ hlink) ih₁ (by simpa only [← e] using ih₂)

omit [DecidableEq ι] in
/-- Nonevasive complexes are not empty. -/
theorem IsNonevasive.ne_bot (h : IsNonevasive K) : K ≠ ⊥ := by
  classical
  induction h using IsNonevasive.induction with
  | point v => exact point_ne_bot v
  | step K v _ _ ih _ =>
    rintro rfl
    exact ih (eq_bot_iff.2 deletion_le)

/-- A point with nonevasive link is a vertex. -/
theorem IsNonevasive.singleton_mem {v : ι} (h : IsNonevasive (link K {v})) :
    ({v} : Finset ι) ∈ K :=
  mem_of_link_ne_bot (Finset.singleton_nonempty v) h.ne_bot

/-- **The recursion for nonevasive complexes**: `K` is nonevasive if and only if it is a point or
has a vertex `v` such that `K ∖ {v}` and the link of `v` are nonevasive. -/
theorem isNonevasive_iff : IsNonevasive K ↔ (∃ v, K = point v) ∨
    ∃ v, ({v} : Finset ι) ∈ K ∧ IsNonevasive (deletion K {v}) ∧ IsNonevasive (link K {v}) := by
  constructor
  · intro h
    induction h using IsNonevasive.induction with
    | point v => exact Or.inl ⟨v, rfl⟩
    | step K v hdel hlink _ _ => exact Or.inr ⟨v, hlink.singleton_mem, hdel, hlink⟩
  · rintro (⟨v, rfl⟩ | ⟨v, -, hdel, hlink⟩)
    exacts [.point v, .of_deletion_link hdel hlink]

/-- **Nonevasive complexes are collapsible.** -/
theorem IsNonevasive.collapsible (h : IsNonevasive K) : Collapsible K := by
  induction h using IsNonevasive.induction with
  | point v => exact .point v
  | step K v _ _ ih₁ ih₂ =>
    exact .of_collapsesTo (collapsesTo_deletion_singleton_of_collapsible_link ih₂) ih₁

/-- Nonevasive complexes are finite. -/
theorem IsNonevasive.finite_faces (h : IsNonevasive K) : K.faces.Finite :=
  h.collapsible.finite_faces

/-! ### NE-reductions -/

theorem elementaryNEReducesTo_iff :
    ElementaryNEReducesTo K L ↔ ∃ v : ι, IsNonevasive (link K {v}) ∧ L = deletion K {v} := by
  refine exists_congr fun v => and_congr_left' (iff_of_eq (congrArg _ ?_))
  congr!

namespace NEReducesTo

omit [DecidableEq ι] in
@[refl]
theorem refl (K : PreAbstractSimplicialComplex ι) : NEReducesTo K K :=
  Relation.ReflTransGen.refl

omit [DecidableEq ι] in
@[trans]
theorem trans (h : NEReducesTo K L) (h' : NEReducesTo L M) : NEReducesTo K M :=
  Relation.ReflTransGen.trans h h'

/-- The removal of a vertex with nonevasive link is an NE-reduction. -/
theorem deletion {v : ι} (h : IsNonevasive (link K {v})) :
    NEReducesTo K (deletion K {v}) :=
  Relation.ReflTransGen.single (elementaryNEReducesTo_iff.2 ⟨v, h, rfl⟩)

/-- Induction over NE-reductions with a fixed target: the first step is split off. -/
@[elab_as_elim]
theorem head_induction {motive : ∀ K : PreAbstractSimplicialComplex ι, NEReducesTo K L → Prop}
    (refl : motive L (.refl L))
    (head : ∀ (K : PreAbstractSimplicialComplex ι) (v : ι) (hv : IsNonevasive (link K {v}))
      (h : NEReducesTo (PreAbstractSimplicialComplex.deletion K {v}) L),
        motive _ h → motive K (trans (.deletion hv) h))
    {K : PreAbstractSimplicialComplex ι} (h : NEReducesTo K L) : motive K h := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact refl
  | head hAB hBL ih =>
    obtain ⟨v, hv, rfl⟩ := elementaryNEReducesTo_iff.1 hAB
    exact head _ v hv hBL ih

omit [DecidableEq ι] in
/-- **NE-reductions are collapses.** -/
theorem collapsesTo (h : NEReducesTo K L) : CollapsesTo K L := by
  classical
  induction h using head_induction with
  | refl => exact .refl L
  | head K v hv _ ih =>
    exact (collapsesTo_deletion_singleton_of_collapsible_link hv.collapsible).trans ih

omit [DecidableEq ι] in
theorem le (h : NEReducesTo K L) : L ≤ K := h.collapsesTo.le

omit [DecidableEq ι] in
/-- If `K` NE-reduces to a nonevasive complex, then `K` is nonevasive. -/
theorem isNonevasive (h : NEReducesTo K L) (hL : IsNonevasive L) : IsNonevasive K := by
  classical
  induction h using head_induction with
  | refl => exact hL
  | head K v hv _ ih => exact .of_deletion_link ih hv

omit [DecidableEq ι] in
/-- An NE-reduction leaves the full subcomplex on the remaining vertices. -/
theorem eq_fullSub (h : NEReducesTo K L) : L = fullSub K {v | ({v} : Finset ι) ∈ L} := by
  classical
  induction h using head_induction with
  | refl =>
    refine le_antisymm (fun σ hσ => ⟨hσ, fun v hv => ?_⟩) (fullSub_le _ _)
    exact (L.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)
  | head K v hv h ih =>
    refine le_antisymm (ih.le.trans fun σ hσ => ⟨deletion_le hσ.1, hσ.2⟩) fun σ hσ => ?_
    rw [ih]
    refine ⟨mem_deletion.2 ⟨hσ.1, fun hvσ => ?_⟩, hσ.2⟩
    exact (mem_deletion.1 (h.le (hσ.2 (Finset.singleton_subset_iff.1 hvσ)))).2
      Finset.Subset.rfl

omit [DecidableEq ι] in
/-- NE-reductions preserve the property of being different from `⊥`. -/
theorem ne_bot (h : NEReducesTo K L) (hK : K ≠ ⊥) : L ≠ ⊥ := by
  classical
  induction h using head_induction with
  | refl => exact hK
  | head K v hv _ ih =>
    refine ih fun hbot => hv.ne_bot (eq_bot_iff.2 ?_)
    exact (link_le_deletion_of_nonempty (Finset.singleton_nonempty v)).trans hbot.le

end NEReducesTo

omit [DecidableEq ι] in
/-- A complex is nonevasive if and only if it NE-reduces to a point. -/
theorem isNonevasive_iff_exists_point : IsNonevasive K ↔ ∃ v, NEReducesTo K (point v) := by
  classical
  refine ⟨fun h => ?_, fun ⟨v, h⟩ => h.isNonevasive (.point v)⟩
  induction h using IsNonevasive.induction with
  | point v => exact ⟨v, .refl _⟩
  | step K v _ hlink ih _ =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w, (NEReducesTo.deletion hlink).trans hw⟩

omit [DecidableEq ι] in
/-- An NE-reduction does not change the Euler characteristic. -/
theorem NEReducesTo.eulerChar_eq (h : NEReducesTo K L) : K.eulerChar = L.eulerChar :=
  h.collapsesTo.eulerChar_eq

omit [DecidableEq ι] in
/-- The reduced Euler characteristic of a nonevasive complex is `0`. -/
theorem IsNonevasive.reducedEulerChar_eq_zero (h : IsNonevasive K) : K.reducedEulerChar = 0 := by
  classical
  rw [reducedEulerChar_def, h.collapsible.eulerChar_eq_one, sub_self]

/-! ### Cones -/

/-- **Finite cones are nonevasive.** -/
theorem IsNonevasive.of_isCone {c : ι} (h : IsCone K c) (hK : K.faces.Finite) :
    IsNonevasive K := by
  induction hn : K.faces.ncard using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    by_cases hne : K = PreAbstractSimplicialComplex.point c
    · exact hne ▸ .point c
    · obtain ⟨σ, hσ, hcσ⟩ := h.exists_notMem_of_ne_point hne
      obtain ⟨v, hvσ⟩ := (K.isRelLowerSet_faces hσ).1
      have hvc : v ≠ c := fun e => hcσ (e ▸ hvσ)
      have hv : ({v} : Finset ι) ∈ K := (K.isRelLowerSet_faces hσ).2
        (Finset.singleton_subset_iff.2 hvσ) (Finset.singleton_nonempty v)
      have key : ∀ L ≤ PreAbstractSimplicialComplex.deletion K {v}, L.faces.Finite ∧
          L.faces.ncard < n := fun L hL => by
        refine ⟨hK.subset (hL.trans deletion_le), hn ▸ Set.ncard_lt_ncard ⟨hL.trans deletion_le,
          fun hle => ?_⟩ hK⟩
        exact (mem_deletion.1 (hL (hle hv))).2 Finset.Subset.rfl
      have h₁ := key _ le_rfl
      have h₂ := key _ (link_le_deletion_of_nonempty (Finset.singleton_nonempty v))
      exact .of_deletion_link (ih _ h₁.2 (isCone_deletion h (Finset.singleton_nonempty v)
        (fun e => hvc (Finset.mem_singleton.1 e).symm)) h₁.1 rfl)
        (ih _ h₂.2 (isCone_link_of_dominated hvc.symm hv
          fun _ hτ _ => h.insert_mem hτ) h₂.1 rfl)

end Basic

/-! ### Relabelling the vertices -/

section Relabel

variable {κ : Type*} [DecidableEq ι] [DecidableEq κ] {K L : PreAbstractSimplicialComplex ι}

private theorem link_map_singleton {f : ι → κ} (hf : Function.Injective f) (v : ι) :
    link (K.map f) {f v} = (link K {v}).map f := by
  rw [map_link f hf, Finset.image_singleton]

omit [DecidableEq ι] in
private theorem deletion_map_singleton {f : ι → κ} (hf : Function.Injective f) (v : ι) :
    deletion (K.map f) {f v} = (deletion K {v}).map f := by
  rw [map_deletion f hf, Finset.image_singleton]

omit [DecidableEq ι] in
/-- An injective relabelling of a nonevasive complex is nonevasive. -/
theorem IsNonevasive.map (h : IsNonevasive K) {f : ι → κ} (hf : Function.Injective f) :
    IsNonevasive (K.map f) := by
  classical
  induction h using IsNonevasive.induction with
  | point v =>
    rw [map_point]
    exact .point (f v)
  | step K v _ _ ih₁ ih₂ =>
    refine .of_deletion_link (v := f v) ?_ ?_
    · rwa [deletion_map_singleton hf]
    · rwa [link_map_singleton hf]

omit [DecidableEq ι] in
/-- An injective relabelling preserves and reflects nonevasive complexes. -/
theorem IsNonevasive.map_iff_of_injective {f : ι → κ} (hf : Function.Injective f) :
    IsNonevasive (K.map f) ↔ IsNonevasive K := by
  classical
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  generalize hM : K.map f = M at h
  induction h using IsNonevasive.induction generalizing K with
  | point w =>
    have hw : ({w} : Finset κ) ∈ K.map f := hM ▸ singleton_mem_point.2 rfl
    obtain ⟨v, -, rfl⟩ := singleton_mem_map_iff.1 hw
    rw [← map_point] at hM
    exact map_injective hf hM ▸ .point v
  | step M w _ hlink ih₁ ih₂ =>
    subst hM
    obtain ⟨v, -, rfl⟩ := singleton_mem_map_iff.1 hlink.singleton_mem
    exact .of_deletion_link (ih₁ (deletion_map_singleton hf v).symm)
      (ih₂ (link_map_singleton hf v).symm)

omit [DecidableEq ι] in
/-- An injective relabelling carries NE-reductions to NE-reductions. -/
theorem NEReducesTo.map (h : NEReducesTo K L) {f : ι → κ} (hf : Function.Injective f) :
    NEReducesTo (K.map f) (L.map f) := by
  classical
  induction h using NEReducesTo.head_induction with
  | refl => exact .refl _
  | head K v hv _ ih =>
    refine NEReducesTo.trans ?_ ih
    rw [← deletion_map_singleton hf]
    refine .deletion ?_
    rw [link_map_singleton hf]
    exact hv.map hf

omit [DecidableEq ι] in
/-- An injective relabelling preserves and reflects NE-reductions. -/
theorem NEReducesTo.map_iff_of_injective {f : ι → κ} (hf : Function.Injective f) :
    NEReducesTo (K.map f) (L.map f) ↔ NEReducesTo K L := by
  classical
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  generalize hM : K.map f = M at h
  induction h using NEReducesTo.head_induction generalizing K with
  | refl => exact map_injective hf hM ▸ .refl _
  | head M w hw _ ih =>
    subst hM
    obtain ⟨v, -, rfl⟩ := singleton_mem_map_iff.1 hw.singleton_mem
    rw [link_map_singleton hf, IsNonevasive.map_iff_of_injective hf] at hw
    exact (NEReducesTo.deletion hw).trans (ih (deletion_map_singleton hf v).symm)

/-- A map that is injective on a set `S` of vertices agrees, on complexes with vertices in `S`,
with an injective map into a larger set of vertices. -/
private theorem exists_injective_map_eq_map_inl {S : Set ι} {f : ι → κ} (hf : S.InjOn f) :
    ∃ g : ι → κ ⊕ ι, Function.Injective g ∧ ∀ K : PreAbstractSimplicialComplex ι,
      (∀ x, ({x} : Finset ι) ∈ K → x ∈ S) → K.map g = (K.map f).map Sum.inl := by
  classical
  refine ⟨fun x => if x ∈ S then Sum.inl (f x) else Sum.inr x, fun x y hxy => ?_, fun K hK => ?_⟩
  · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ↓reduceIte,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
    · exact hf hx hy hxy
    · exact hxy
  · rw [map_map]
    exact map_congr fun x hx => ite_eq_left (hK x hx)

omit [DecidableEq ι] in
/-- A relabelling that is injective on the vertices of `K` carries an NE-reduction of `K` to an
NE-reduction. -/
theorem NEReducesTo.map_of_injOn (h : NEReducesTo K L) {f : ι → κ}
    (hf : Set.InjOn f {x | ({x} : Finset ι) ∈ K}) : NEReducesTo (K.map f) (L.map f) := by
  classical
  obtain ⟨g, hg, hgf⟩ := exists_injective_map_eq_map_inl hf
  rw [← NEReducesTo.map_iff_of_injective (Sum.inl_injective (β := ι)), ← hgf K fun _ => id,
    ← hgf L fun _ hx => h.le hx]
  exact h.map hg

omit [DecidableEq ι] in
/-- A relabelling that is injective on the vertices of `K` preserves and reflects that `K` is
nonevasive. -/
theorem IsNonevasive.map_iff_of_injOn {f : ι → κ} (hf : Set.InjOn f {x | ({x} : Finset ι) ∈ K}) :
    IsNonevasive (K.map f) ↔ IsNonevasive K := by
  classical
  obtain ⟨g, hg, hgf⟩ := exists_injective_map_eq_map_inl hf
  rw [← IsNonevasive.map_iff_of_injective (Sum.inl_injective (β := ι)), ← hgf K fun _ => id,
    IsNonevasive.map_iff_of_injective hg]

end Relabel

/-! ### Full subcomplexes -/

/-- If for every set `S'` of vertices with `T ⊆ S' ⊆ S` and `S' ≠ T` some vertex of `S'` outside `T`
has a nonevasive link in the full subcomplex on `S'`, then the full subcomplex on `S` NE-reduces to
that on `T`. -/
theorem neReducesTo_fullSub_of_exists [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    {S T : Set ι} (hTS : T ⊆ S) (hfin : (S \ T).Finite)
    (h : ∀ S' ⊆ S, T ⊆ S' → (S' \ T).Nonempty →
      ∃ v ∈ S' \ T, IsNonevasive (link (fullSub K S') {v})) :
    NEReducesTo (fullSub K S) (fullSub K T) := by
  induction hn : (S \ T).ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨v, hv, hlink⟩ := h S Set.Subset.rfl hTS hne
      have hstep := NEReducesTo.deletion hlink
      rw [deletion_fullSub] at hstep
      have hss : (S \ {v}) \ T ⊂ S \ T :=
        ⟨fun y hy => ⟨hy.1.1, hy.2⟩, fun hle => (hle hv).1.2 rfl⟩
      exact hstep.trans (ih _ (hn ▸ Set.ncard_lt_ncard hss hfin)
        (fun y hy => ⟨hTS hy, fun e => hv.2 ((e : y = v) ▸ hy)⟩) (hfin.subset hss.subset)
        (fun S' hS' => h S' (hS'.trans Set.sdiff_subset)) rfl)
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      rw [Set.Subset.antisymm hne hTS]

/-! ### Joins -/

section Join

variable {α β : Type*}

/-- The join of finite complexes is finite. -/
theorem finite_faces_join {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (PreAbstractSimplicialComplex.join K L).faces.Finite := by
  refine Set.Finite.of_finite_image (f := Finset.sumEquiv)
    (Set.Finite.subset ((hK.insert ∅).prod (hL.insert ∅)) ?_) Finset.sumEquiv.injective.injOn
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨(mem_join_iff.1 hσ).2.1, (mem_join_iff.1 hσ).2.2⟩

variable [DecidableEq α] [DecidableEq β] {K K' : PreAbstractSimplicialComplex α}
  {L L' : PreAbstractSimplicialComplex β}

/-- The link of a vertex `v` of the first factor of a join `K * L` is `lk_K v * L`. -/
theorem link_join_inl {v : α} (hv : ({v} : Finset α) ∈ K) :
    link (PreAbstractSimplicialComplex.join K L) {Sum.inl v} =
      PreAbstractSimplicialComplex.join (link K {v}) L := by
  have h := link_join (K := K) (L := L) (s := {v}) (t := ∅) (Or.inr hv) (Or.inl rfl)
  rwa [link_empty, show ({v} : Finset α).disjSum (∅ : Finset β) = {Sum.inl v} from rfl] at h

omit [DecidableEq α] [DecidableEq β] in
/-- Deleting a vertex `v` of the first factor from a join `K * L` gives `(K ∖ {v}) * L`. -/
theorem deletion_join_inl {v : α} :
    deletion (PreAbstractSimplicialComplex.join K L) {Sum.inl v} =
      PreAbstractSimplicialComplex.join (deletion K {v}) L := by
  refine SetLike.ext fun σ => ?_
  simp only [mem_deletion, mem_join_iff, Finset.singleton_subset_iff, ← Finset.mem_toLeft]
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨h₁, h₂.imp_right fun h => ⟨h, h₄⟩, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨h₁, h₂.imp_right And.left, h₃⟩, ?_⟩
    rcases h₂ with h | h
    · simp [h]
    · exact h.2

/-- **The join of a nonevasive and a finite complex is nonevasive.** -/
theorem IsNonevasive.join (hK : IsNonevasive K) (hL : L.faces.Finite) :
    IsNonevasive (PreAbstractSimplicialComplex.join K L) := by
  induction hK using IsNonevasive.induction with
  | point v =>
    refine .of_isCone (c := Sum.inl v) ⟨?_, fun σ hσ => ?_⟩
      (finite_faces_join (IsNonevasive.point v).finite_faces hL)
    · exact map_inl_mem_join (mem_point.2 rfl : ({v} : Finset α) ∈ _)
    · obtain ⟨-, h₂, h₃⟩ := mem_join_iff.1 hσ
      refine mem_join_iff.2 ⟨Finset.insert_nonempty _ _, Or.inr ?_, ?_⟩
      · rw [Finset.toLeft_insert_inl]
        rcases h₂ with h | h
        · simp [h]
        · rw [mem_point.1 h]
          simp
      · rwa [Finset.toRight_insert_inl]
  | step K v _ hlink ih₁ ih₂ =>
    refine .of_deletion_link (v := Sum.inl v) ?_ ?_
    · rwa [deletion_join_inl]
    · rwa [link_join_inl hlink.singleton_mem]

/-- The join of a finite and a nonevasive complex is nonevasive. -/
theorem IsNonevasive.join_right (hL : IsNonevasive L) (hK : K.faces.Finite) :
    IsNonevasive (PreAbstractSimplicialComplex.join K L) := by
  rw [← map_join_swap]
  exact (hL.join hK).map Sum.swap_leftInverse.injective

omit [DecidableEq α] [DecidableEq β] in
/-- **Joins with a finite complex preserve NE-reductions.** -/
theorem NEReducesTo.join (h : NEReducesTo K K') (hL : L.faces.Finite) :
    NEReducesTo (PreAbstractSimplicialComplex.join K L)
      (PreAbstractSimplicialComplex.join K' L) := by
  classical
  induction h using NEReducesTo.head_induction with
  | refl => exact .refl _
  | head K v hv _ ih =>
    refine NEReducesTo.trans ?_ ih
    rw [← deletion_join_inl]
    refine .deletion ?_
    rw [link_join_inl hv.singleton_mem]
    exact hv.join hL

omit [DecidableEq α] [DecidableEq β] in
/-- Joins with a finite complex preserve NE-reductions, in the second factor. -/
theorem NEReducesTo.join_right (h : NEReducesTo L L') (hK : K.faces.Finite) :
    NEReducesTo (PreAbstractSimplicialComplex.join K L)
      (PreAbstractSimplicialComplex.join K L') := by
  classical
  rw [← map_join_swap, ← map_join_swap (K := L')]
  exact (h.join hK).map Sum.swap_leftInverse.injective

omit [DecidableEq α] in
/-- The cone with a new apex over a finite complex is nonevasive. -/
theorem isNonevasive_cone (hK : K.faces.Finite) :
    IsNonevasive (PreAbstractSimplicialComplex.cone K) := by
  classical
  exact .of_isCone (isCone_cone K) (finite_faces_cone hK)

end Join

end TopComb
