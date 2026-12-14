module

public import TopologicalFLM.OptimalPairs

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

/-! ### Pairs of weights with valid supports

Exchange families (here) and the radial frames of Lemma 16 (`RadialTriangulation.lean`) both
describe a simplicial complex by pairs `(p, q)` of nonnegative weights of total mass one whose
supports form a valid pair. The following blocks are shared by the two constructions; validity is
any relation on pairs of vertex sets that passes to subsets. -/

namespace LP
open AbstractSimplicialComplex TauCeti.SetLike
variable {V : Type*} [Fintype V] (Valid : Set V → Set V → Prop)

/-- Nonnegative pairs of weights whose supports form a valid pair form a closed set. -/
theorem isClosed_validPairs (sub : ∀ {s t u v}, Valid s t → u ⊆ s → v ⊆ t → Valid u v) :
    IsClosed {w : W V × W V | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ Valid (supported w.1) (supported w.2)} := by
  have close (s : Set V) : IsClosed {p : W V | supported p ⊆ s} := by
    have eq : {p : W V | supported p ⊆ s} = ⋂ i ∈ sᶜ, {p | p i ≤ 0} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
      exact ⟨fun h i hi => le_of_not_gt (fun hh => hi (h hh)),fun h i hi => by
        by_contra he; exact (h i he).not_gt hi⟩
    rw [eq]; exact isClosed_biInter (fun i _ => isClosed_le (continuous_apply i) continuous_const)
  have eq : {w : W V × W V | Valid (supported w.1) (supported w.2)} =
      ⋃ s : Set V, ⋃ t : Set V, ⋃ (_ : Valid s t),
        {w : W V × W V | supported w.1 ⊆ s ∧ supported w.2 ⊆ t} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun h => ⟨_,_,h,Subset.rfl,Subset.rfl⟩,fun ⟨_,_,h,hs,ht⟩ => sub h hs ht⟩
  have hv : IsClosed {w : W V × W V | Valid (supported w.1) (supported w.2)} := by
    rw [eq]
    exact isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun t =>
      isClosed_iUnion_of_finite fun _ =>
        ((close s).preimage continuous_fst).inter ((close t).preimage continuous_snd)
  exact (isClosed_Ici.preimage continuous_fst).inter
    ((isClosed_Ici.preimage continuous_snd).inter hv)

omit Valid in
/-- Pairs of nonnegative weights in a closed set with total cost one form a compact set, if the
cost of a nonnegative weight bounds each of its coordinates. -/
theorem isCompact_of_le_cost {c : Obj V} (le_cost : ∀ p : W V, 0 ≤ p → ∀ i, p i ≤ c p)
    {S : Set (W V × W V)} (hS : IsClosed S) (hnn : ∀ w ∈ S, 0 ≤ w.1 ∧ 0 ≤ w.2) :
    IsCompact (S ∩ {w | c (w.1 + w.2) = 1}) := by
  apply (isCompact_Icc (a := (0 : W V × W V)) (b := (1,1))).of_isClosed_subset
    (hS.inter (isClosed_eq (c.continuous_of_finiteDimensional.comp
      (continuous_fst.add continuous_snd)) continuous_const))
  rintro w ⟨hw,he⟩
  obtain ⟨h₁,h₂⟩ := hnn w hw
  have hp (i) : w.1 i + w.2 i ≤ 1 := (le_cost _ (add_nonneg h₁ h₂) i).trans_eq he
  exact ⟨⟨h₁,h₂⟩,⟨fun i => (le_add_of_nonneg_right (h₂ i)).trans (hp i),
    fun i => (le_add_of_nonneg_left (h₁ i)).trans (hp i)⟩⟩

/-- The simplicial complex on `V` whose faces are the nonempty sets covered by a valid pair. -/
def pairComplex (single : ∀ a, Valid {a} ∅) : AbstractSimplicialComplex V where
  faces := {u | u.Nonempty ∧ ∃ s t, Valid s t ∧ (↑u : Set V) ⊆ s ∪ t}
  isRelLowerSet_faces := by
    rintro _ ⟨ha,s,t,hv,hs⟩
    exact ⟨ha,fun _ h hn => ⟨hn,s,t,hv,fun _ hi => hs (h hi)⟩⟩
  singleton_mem a := ⟨Finset.singleton_nonempty _,{a},∅,single a,by simp⟩

variable {Valid}

/-- The point of `|pairComplex Valid single|` with barycentric coordinates `p + q`, for
nonnegative weights `p`, `q` of total mass one whose supports form a valid pair. -/
def pairPoint {single : ∀ a, Valid {a} ∅} (p q : W V) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hv : Valid (supported p) (supported q)) (hm : ∑ i, (p i + q i) = 1) :
    (pairComplex Valid single).Realization := by
  classical
  let x : V →₀ ℝ := Finsupp.equivFunOnFinite.symm (p + q)
  have he (i) : x i = p i + q i := rfl
  have nn (i) : 0 ≤ x i := add_nonneg (hp i) (hq i)
  have hu : x.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hm
  refine ⟨x,mem_realization_iff.mpr ⟨x.support,?_,?_⟩⟩
  · refine ⟨Finsupp.support_nonempty_iff.mpr (by intro h; simp [h] at hu),_,_,hv,?_⟩
    intro i hi
    have e := (nn i).lt_of_ne' (Finsupp.mem_support_iff.mp hi)
    rw [he] at e
    change 0 < p i ∨ 0 < q i
    by_contra! hh
    linarith [hh.1,hh.2]
  let _ : DecidableEq V := Classical.decEq _
  rw [Finset.coe_image,mem_standardSimplex_iff]
  exact ⟨nn,hu,Finset.Subset.rfl⟩

/-- `pairPoint` is continuous in the weights. -/
theorem continuous_pairPoint {single : ∀ a, Valid {a} ∅} {X : Type*} [TopologicalSpace X]
    {f : X → W V × W V} (hf : Continuous f) (h₁ : ∀ x, 0 ≤ (f x).1) (h₂ : ∀ x, 0 ≤ (f x).2)
    (hv : ∀ x, Valid (supported (f x).1) (supported (f x).2))
    (hm : ∀ x, ∑ i, ((f x).1 i + (f x).2 i) = 1) :
    Continuous fun x => pairPoint (single := single) _ _ (h₁ x) (h₂ x) (hv x) (hm x) :=
  ((pairComplex Valid single).isClosedEmbedding_realization_coe
    (Set.toFinite _)).isEmbedding.isInducing.continuous_iff.mpr
      ((continuous_fst.add continuous_snd).comp hf)

/-- Two points `pairPoint` agree exactly when their weights have the same sum. -/
theorem pairPoint_eq_iff {single : ∀ a, Valid {a} ∅} {p q p' q' : W V}
    {hp hq hv hm hp' hq' hv' hm'} :
    pairPoint (single := single) p q hp hq hv hm = pairPoint p' q' hp' hq' hv' hm' ↔
      p + q = p' + q' :=
  ⟨fun h => congrArg (fun a : (pairComplex Valid single).Realization => ⇑a.val) h,
    fun h => (pairComplex Valid single).injective_realization_coe h⟩

/-- Every point of `|pairComplex Valid single|` has barycentric coordinates `p + q` for
nonnegative weights `p`, `q` of total mass one whose supports form a valid pair. -/
theorem exists_pairPoint (sub : ∀ {s t u v}, Valid s t → u ⊆ s → v ⊆ t → Valid u v)
    {single : ∀ a, Valid {a} ∅} (x : (pairComplex Valid single).Realization) :
    ∃ p q : W V, 0 ≤ p ∧ 0 ≤ q ∧ Valid (supported p) (supported q) ∧
      ∑ i, (p i + q i) = 1 ∧ p + q = ⇑x.val := by
  classical
  obtain ⟨_,s,t,hv,hs⟩ := (pairComplex Valid single).support_mem x
  let p (i : V) := if i ∈ s then x.val i else 0
  let q (i : V) := if i ∈ s then 0 else x.val i
  have he : p + q = ⇑x.val := funext fun i => by
    change p i + q i = x.val i
    unfold p q; split_ifs <;> simp
  have nn (i) := Realization.nonneg _ x i
  refine ⟨p,q,fun i => ?_,fun i => ?_,sub hv ?_ ?_,?_,he⟩
  · change 0 ≤ p i; unfold p; split_ifs <;> simp [nn]
  · change 0 ≤ q i; unfold q; split_ifs <;> simp [nn]
  · intro i hi; by_contra h; simp [supported,p,h] at hi
  · intro i hi
    by_cases h : i ∈ s
    · simp [supported,q,h] at hi
    have hh : 0 < x.val i := by simpa [supported,q,h] using hi
    exact (hs (Finsupp.mem_support_iff.mpr hh.ne')).resolve_left h
  · refine (Finset.sum_congr rfl fun i _ => congrFun he i).trans ?_
    rw [← Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl)]
    exact Realization.sum_eq_one _ _

end LP

namespace Exchange.Family
open LP AbstractSimplicialComplex TauCeti.SetLike
variable {α : Type*} [Fintype α] [DecidableEq α] (F : Family α)

abbrev D := {w : F.Duo // F.Full w}
def back (w : F.D) : F.D := ⟨w.val.swap,w.property.swap F⟩

omit [Fintype α] in
theorem unsigned_cont : Continuous F.unsigned := continuous_fst.add continuous_snd
omit [Fintype α] in
theorem mass_cont : Continuous F.mass := F.cost.continuous_of_finiteDimensional.comp F.unsigned_cont
theorem output_cont : Continuous F.output :=
  (F.M.continuous_of_finiteDimensional.comp continuous_fst).sub (F.M.continuous_of_finiteDimensional.comp continuous_snd)

theorem ok_closed : IsClosed {w | F.OK w} :=
  isClosed_validPairs F.Valid fun h hu hv => h.sub F hu hv

instance : CompactSpace F.D := by
  change CompactSpace ↥({w | F.OK w} ∩ {w : F.Duo | F.cost (w.1 + w.2) = 1})
  exact isCompact_iff_compactSpace.mp
    (isCompact_of_le_cost F.le_cost F.ok_closed fun _ hw => ⟨hw.1,hw.2.1⟩)

def complex : AbstractSimplicialComplex F.V :=
  pairComplex F.Valid fun a =>
    ⟨F.singleton _,(F.singleton a).sub (empty_subset _),by simp [Apart]⟩

def bary (w : F.D) : F.complex.Realization :=
  pairPoint w.val.1 w.val.2 w.property.1.1 w.property.1.2.1 w.property.1.2.2 w.property.2

theorem bary_cont : Continuous F.bary :=
  continuous_pairPoint continuous_subtype_val _ _ _ _

theorem bary_onto : Function.Surjective F.bary := by
  intro x
  obtain ⟨p,q,hp,hq,hv,hm,he⟩ := exists_pairPoint (fun h hu hv => h.sub F hu hv) x
  exact ⟨⟨(p,q),⟨hp,hq,hv⟩,hm⟩,F.complex.injective_realization_coe he⟩

theorem bary_eq (w z : F.D) : F.bary w = F.bary z ↔ w = z ∨ w = F.back z :=
  pairPoint_eq_iff.trans ⟨fun he => (F.unsigned_inj w.property z.property he).imp Subtype.ext
    Subtype.ext, by rintro (rfl|rfl); exacts [rfl, F.unsigned_swap _]⟩

end Exchange.Family

end TopologicalFLM
