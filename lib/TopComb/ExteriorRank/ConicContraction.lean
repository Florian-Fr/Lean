module

public import TopComb.ExteriorRank.DisjointChains

@[expose] public section

/-!
# Conic contraction

A family `S` of finite sets is conic (`Conic`) if every bounded vertex support has an
external cone vertex; it is robustly conic (`RobustConic S L M`) if every support of size at most
`L` has at least `M` distinct cone vertices. The elementary coning contraction gives a chain
homotopy on all faces up to a degree (`conic_homotopy`), hence augmented exactness
(`conic_augmentation_exact`), with the support cutoff `supportBound`.

* `Link S T`: the link of a face `T`.
* `robust_link_deletion_exact`: deletion exactness in every iterated link of a robustly conic
  complex.
* `robust_disjoint_boundary_expansion`: the disjoint boundary expansion of
  `TopComb.ExteriorRank.disjoint_boundary_expansion` in every eligible link of a robustly conic
  complex, without an exactness hypothesis.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- The support cutoff for the elementary coning contraction. -/
def supportBound : ℕ → ℕ
  | 0 => 1
  | p+1 => (p+1)+(p+1)*supportBound p+1

lemma supportBound_step (p : ℕ) : supportBound p ≤ supportBound (p+1) := by
  rw [supportBound]
  have h := Nat.le_mul_of_pos_left (supportBound p) (by omega : 0<p+1)
  omega

lemma supportBound_mono : Monotone supportBound :=
  monotone_nat_of_le_succ supportBound_step

/-- The faces of `S` contained in `U`. -/
def Restricted (S : Set (Finset α)) (U : Finset α) : Set (Finset α) :=
  {s | s ∈ S ∧ s ⊆ U}

/-- Every bounded vertex support has an external cone vertex. -/
def Conic (S : Set (Finset α)) (L : ℕ) : Prop :=
  ∀ U : Finset α, U.card≤L → ∃ a : α, a∉U ∧
    ∀ s ∈ S, s ⊆ U → insert a s ∈ S

omit [Fintype α] [LinearOrder α] in
lemma supp_restrict_mono (S : Set (Finset α)) (U W : Finset α) (n : ℕ)
    (hUW : U⊆W) (c : Finset α →₀ F) (hc : supp F (Restricted S U) n c) :
    supp F (Restricted S W) n c := by
  rw [supp_iff] at hc ⊢
  intro s hs
  obtain ⟨⟨hS,hsub⟩,hn⟩ := hc s hs
  exact ⟨⟨hS,hsub.trans hUW⟩,hn⟩

omit [Fintype α] [LinearOrder α] in
lemma supp_restrict_forget (S : Set (Finset α)) (U : Finset α) (n : ℕ)
    (c : Finset α →₀ F) (hc : supp F (Restricted S U) n c) :
    supp F S n c := by
  rw [supp_iff] at hc ⊢
  intro s hs
  exact ⟨(hc s hs).1.1,(hc s hs).2⟩

omit [Fintype α] [LinearOrder α] in
lemma chain_sum_single (c : Finset α →₀ F) :
    c = ∑ s ∈ c.support, single s (c s) := by
  exact (Finsupp.sum_single c).symm

omit [Fintype α] in
lemma linearCombination_bdFace (h : Finset α → (Finset α →₀ F)) (s : Finset α) :
    Finsupp.linearCombination F h (bdFace F s) =
      ∑ v ∈ s, sgn F s v • h (s.erase v) := by
  simp [bdFace,Finsupp.linearCombination_single]

omit [Fintype α] in
lemma bdFace_combination_congr (h k : Finset α → (Finset α →₀ F)) (s : Finset α)
    (he : ∀ v∈s, h (s.erase v) = k (s.erase v)) :
    Finsupp.linearCombination F h (bdFace F s) =
    Finsupp.linearCombination F k (bdFace F s) := by
  rw [linearCombination_bdFace,linearCombination_bdFace]
  apply Finset.sum_congr rfl
  intro v hv
  rw [he v hv]

omit [Fintype α] in
/-- The chain homotopy identity extends from every supported basis face. -/
lemma homotopy_on_chain (h : Finset α → (Finset α →₀ F)) (c : Finset α →₀ F)
    (hc : ∀ s∈c.support, bd F (h s) +
      Finsupp.linearCombination F h (bdFace F s) = single s 1) :
    bd F (Finsupp.linearCombination F h c) +
      Finsupp.linearCombination F h (bd F c) = c := by
  let H := Finsupp.linearCombination F h
  let L := (bd F).comp H + H.comp (bd F)
  change L c = c
  calc
    L c = L (∑ s∈c.support, single s (c s)) := congrArg L (chain_sum_single c)
    _ = ∑ s∈c.support, single s (c s) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro s hs
      change bd F (H (single s (c s))) + H (bd F (single s (c s))) = _
      rw [bd_single]
      simp only [H,Finsupp.linearCombination_single,map_smul,← smul_add,hc s hs,
        Finsupp.smul_single_one]
    _ = c := (chain_sum_single c).symm

omit [Fintype α] in
lemma cone_supp_restrict (S : Set (Finset α)) (U : Finset α) (n : ℕ)
    (a : α) (ha : a∉U) (hcone : ∀ s∈S,s⊆U→insert a s∈S)
    (c : Finset α →₀ F) (hc : supp F (Restricted S U) n c) :
    supp F (Restricted S (insert a U)) (n+1) (cone F a c) := by
  rw [supp_iff] at hc
  rw [chain_sum_single c,map_sum]
  change (∑ s∈c.support, cone F a (single s (c s))) ∈
    Finsupp.supported F F (faces (Restricted S (insert a U)) (n+1))
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨⟨hsS,hsub⟩,hn⟩ := hc s (Finsupp.mem_support_iff.mp hs)
  have hnot : a∉s := fun h => ha (hsub h)
  rw [cone_single,coneFace_of_notMem F hnot]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  apply Finsupp.single_mem_supported
  exact ⟨⟨hcone s hsS hsub,Finset.insert_subset_insert a hsub⟩,
    by rw [Finset.card_insert_of_notMem hnot,hn]⟩

omit [Fintype α] in
lemma cone_cycle_boundary (S : Set (Finset α)) (U : Finset α) (n : ℕ)
    (a : α) (ha : a∉U) (c : Finset α →₀ F)
    (hc : supp F (Restricted S U) n c) (hz : bd F c=0) :
    bd F (cone F a c)=c := by
  have hav : Avoids F a c := by
    intro s hs hmem
    exact ha (((supp_iff F).mp hc s hs).1.2 hmem)
  rw [bd_cone F hav,hz,map_zero,sub_zero]

/-- A bounded support chain homotopy defined on all faces through degree p. -/
def HomotopyData (S : Set (Finset α)) (p : ℕ)
    (h : Finset α → (Finset α →₀ F)) (U : Finset α → Finset α) : Prop :=
  ∀ s∈S, s.card≤p →
    (U s).card ≤ supportBound s.card ∧
    supp F (Restricted S (U s)) (s.card+1) (h s) ∧
    bd F (h s) + Finsupp.linearCombination F h (bdFace F s) = single s 1

omit [Fintype α] in
/-- Construct the new primitive of one face from the previous boundaries. -/
lemma conic_extend_one (S : Set (Finset α))
    (hS : ∀ s∈S, ∀ t⊆s, t∈S) (p L : ℕ) (hL : supportBound (p+1)≤L)
    (hcone : Conic S L)
    (h : Finset α → (Finset α →₀ F)) (U : Finset α → Finset α)
    (hdata : HomotopyData S p h U) (s : Finset α) (hs : s∈S) (hsc : s.card=p+1) :
    ∃ k : Finset α →₀ F, ∃ W : Finset α, W.card≤supportBound s.card ∧
      supp F (Restricted S W) (s.card+1) k ∧
      bd F k + Finsupp.linearCombination F h (bdFace F s)=single s 1 := by
  classical
  let W₀ := s ∪ s.biUnion (fun v => U (s.erase v))
  have hface (v : α) (hv : v∈s) : s.erase v ∈ S ∧ (s.erase v).card=p := by
    exact ⟨hS s hs _ (Finset.erase_subset _ _),by rw [Finset.card_erase_of_mem hv,hsc]; omega⟩
  have hW₀ : W₀.card≤(p+1)+(p+1)*supportBound p := by
    calc
      _ ≤ s.card + (s.biUnion (fun v => U (s.erase v))).card :=
        Finset.card_union_le _ _
      _ ≤ s.card + ∑ v ∈ s, (U (s.erase v)).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ s.card + ∑ _v ∈ s, supportBound p := by
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hvS,hvc⟩ := hface v hv
        simpa only [hvc] using (hdata (s.erase v) hvS (by omega)).1
      _ = _ := by simp [hsc,Finset.sum_const]
  have hcomb : supp F (Restricted S W₀) (p+1)
      (Finsupp.linearCombination F h (bdFace F s)) := by
    rw [linearCombination_bdFace]
    apply Submodule.sum_mem
    intro v hv
    apply Submodule.smul_mem
    obtain ⟨hvS,hvc⟩ := hface v hv
    apply supp_restrict_mono S (U (s.erase v)) W₀ (p+1)
      ((Finset.subset_biUnion_of_mem (fun v => U (s.erase v)) hv).trans Finset.subset_union_right)
    simpa only [hvc] using (hdata (s.erase v) hvS (by omega)).2.1
  let z := single s (1:F) - Finsupp.linearCombination F h (bdFace F s)
  have hz : supp F (Restricted S W₀) (p+1) z := by
    apply Submodule.sub_mem
    · exact Finsupp.single_mem_supported F 1 ⟨⟨hs,Finset.subset_union_left⟩,hsc⟩
    · exact hcomb
  have hhom : bd F (Finsupp.linearCombination F h (bdFace F s))=bdFace F s := by
    have H := homotopy_on_chain h (bdFace F s) (fun t ht => by
      have hb := Finsupp.mem_support_iff.mp ht
      rw [bdFace_apply] at hb
      obtain ⟨v,hv,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
      have hvt : s.erase v=t := by
        by_contra hne
        exact he (by simp [hne])
      subst t
      obtain ⟨hvs,hvc⟩ := hface v hv
      exact (hdata _ hvs (by omega)).2.2)
    simpa only [bd_bdFace,map_zero,add_zero] using H
  have hzb : bd F z=0 := by
    simp only [z,map_sub,bd_single_one,hhom,sub_self]
  have hW : W₀.card≤L := by
    exact hW₀.trans ((by rw [supportBound]; omega : (p+1)+(p+1)*supportBound p ≤
      supportBound (p+1)).trans hL)
  obtain ⟨a,ha,hA⟩ := hcone W₀ hW
  refine ⟨cone F a z,insert a W₀,?_,?_,?_⟩
  · rw [hsc,supportBound]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hW₀ _)
  · rw [hsc]
    exact cone_supp_restrict S W₀ (p+1) a ha hA z hz
  · rw [cone_cycle_boundary S W₀ (p+1) a ha z hz hzb]
    simp [z]

omit [Fintype α] in
/-- Elementary contraction on all simplicial faces up to the chosen degree. -/
theorem conic_homotopy (S : Set (Finset α)) (hS : ∀ s∈S, ∀ t⊆s, t∈S)
    (p L : ℕ) (hL : supportBound p ≤ L) (hcone : Conic S L) :
    ∃ h : Finset α → (Finset α →₀ F), ∃ U : Finset α → Finset α,
      HomotopyData S p h U := by
  classical
  induction p with
  | zero =>
    obtain ⟨a,_,ha⟩ := hcone ∅ (by simp)
    refine ⟨fun _ => single {a} 1,fun _ => {a},?_⟩
    intro s hs hsc
    have he : s=∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    have haS : ({a}:Finset α) ∈ S := by simpa using ha ∅ hs (by simp)
    refine ⟨by simp [supportBound],?_,?_⟩
    · exact Finsupp.single_mem_supported F 1 ⟨⟨haS,Finset.Subset.rfl⟩,by simp⟩
    · simp [bd_single_one,bdFace,sgn,pos,Finset.filter_singleton]
  | succ p ih =>
    obtain ⟨h,U,hdata⟩ := ih ((supportBound_step p).trans hL)
    have ex (s : Finset α) : ∃ k : Finset α →₀ F, ∃ W : Finset α,
        (s∈S ∧ s.card=p+1 → W.card≤supportBound s.card ∧
          supp F (Restricted S W) (s.card+1) k ∧
          bd F k+Finsupp.linearCombination F h (bdFace F s)=single s 1) ∧
        (s.card≤p → k=h s ∧ W=U s) := by
      by_cases ht : s∈S ∧ s.card=p+1
      · obtain ⟨k,W,hk⟩ := conic_extend_one S hS p L hL hcone h U hdata s ht.1 ht.2
        exact ⟨k,W,fun _ => hk,fun hl => False.elim (by omega)⟩
      · exact ⟨h s,U s,fun hn => False.elim (ht hn),fun _ => ⟨rfl,rfl⟩⟩
    choose k W hnew hstay using ex
    refine ⟨k,W,?_⟩
    intro s hs hsc
    have he : Finsupp.linearCombination F k (bdFace F s)=
        Finsupp.linearCombination F h (bdFace F s) := by
      apply bdFace_combination_congr
      intro v hv
      exact (hstay (s.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)).1
    by_cases hl : s.card≤p
    · obtain ⟨hk,hW⟩ := hstay s hl
      rw [hk,hW,he]
      exact hdata s hs hl
    · have he' : s.card=p+1 := by omega
      rw [he]
      exact hnew s ⟨hs,he'⟩

omit [Fintype α] in
/-- Augmented chain exactness from the elementary coning contraction. -/
theorem conic_augmentation_exact (S : Set (Finset α))
    (hS : ∀ s∈S, ∀ t⊆s, t∈S) (p L : ℕ)
    (hL : supportBound p≤L) (hcone : Conic S L)
    (z : Finset α →₀ F) (hz : supp F S p z) (hb : bd F z=0) :
    ∃ a : Finset α →₀ F, supp F S (p+1) a ∧ bd F a=z := by
  obtain ⟨h,U,hdata⟩ := conic_homotopy (F:=F) S hS p L hL hcone
  let a := Finsupp.linearCombination F h z
  refine ⟨a,?_,?_⟩
  · change a ∈ Finsupp.supported F F (faces S (p+1))
    unfold a
    rw [chain_sum_single z,map_sum]
    apply Submodule.sum_mem
    intro s hs
    rw [Finsupp.linearCombination_single]
    apply Submodule.smul_mem
    obtain ⟨hsS,hsC⟩ := (supp_iff F).mp hz _ (Finsupp.mem_support_iff.mp hs)
    have hh := (hdata s hsS (by omega)).2.1
    exact supp_restrict_forget S (U s) (p+1) _ (by simpa only [hsC] using hh)
  · have h := homotopy_on_chain h z (fun s hs => by
      obtain ⟨hsS,hsC⟩ := (supp_iff F).mp hz s (Finsupp.mem_support_iff.mp hs)
      exact (hdata s hsS (by omega)).2.2)
    simpa only [hb,map_zero,add_zero,a] using h

end TopComb.ExteriorRank


noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- Every bounded support has the stated number of distinct cone vertices. -/
def RobustConic (S : Set (Finset α)) (L M : ℕ) : Prop :=
  ∀ U : Finset α, U.card≤L → ∃ A : Finset α, M≤A.card ∧
    ∀ a∈A, a∉U ∧ ∀ s∈S, s⊆U → insert a s∈S

/-- The link of `T` in `S`: the faces `s` disjoint from `T` with `T ∪ s ∈ S`. -/
def Link (S : Set (Finset α)) (T : Finset α) : Set (Finset α) :=
  {s | Disjoint T s ∧ T∪s ∈ S}

omit [Fintype α] in
lemma link_down (S : Set (Finset α)) (T : Finset α)
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) :
    ∀ s ∈ Link S T, ∀ t ⊆ s, t ∈ Link S T := by
  intro s hs t ht
  exact ⟨Finset.disjoint_of_subset_right ht hs.1,
    hS (T∪s) hs.2 (T∪t) (Finset.union_subset_union Finset.Subset.rfl ht)⟩

omit [Fintype α] in
lemma link_deletion_conic (S : Set (Finset α)) (T Q : Finset α) (L M R : ℕ)
    (h : RobustConic S L M) (hL : T.card+R≤L) (hM : Q.card<M) :
    Conic (deletion (Link S T) Q) R := by
  intro U hU
  obtain ⟨A,hA,hcone⟩ := h (T∪U) ((Finset.card_union_le _ _).trans (by omega))
  have hnot : ¬ A ⊆ Q := by
    intro hsub
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨a,haA,haQ⟩ := Finset.not_subset.mp hnot
  obtain ⟨ha,haCone⟩ := hcone a haA
  have haT : a∉T := fun h => ha (Finset.mem_union_left _ h)
  have haU : a∉U := fun h => ha (Finset.mem_union_right _ h)
  refine ⟨a,haU,?_⟩
  intro s hs hsub
  have hsT : Disjoint T s := hs.1.1
  have hsQ : Disjoint s Q := hs.2
  have hcone' : insert a (T∪s)∈S :=
    haCone _ hs.1.2 (Finset.union_subset_union Finset.Subset.rfl hsub)
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact Finset.disjoint_insert_right.mpr ⟨haT,hsT⟩
  · rw [Finset.union_insert]
    exact hcone'
  · exact Finset.disjoint_insert_left.mpr ⟨haQ,hsQ⟩

lemma conic_degree_exact (S : Set (Finset α))
    (hS : ∀ s∈S, ∀ t⊆s, t∈S)
    (p L : ℕ) (hL : supportBound p≤L) (hcone : Conic S L) :
    DegreeExact (F:=F) S p := by
  intro z hz hb
  obtain ⟨a,ha,he⟩ := conic_augmentation_exact S hS p L hL hcone
    (chainEquiv.symm z) (by exact (chainDegree_iff _ _ _).mp hz) (by
      apply (chainEquiv (F:=F) (α:=α)).injective
      exact hb.trans (chainEquiv.map_zero.symm))
  refine ⟨chainEquiv a,(chainDegree_iff _ _ _).mpr (by simpa only [LinearEquiv.symm_apply_apply]
      using ha),?_⟩
  change chainEquiv (bd F (chainEquiv.symm (chainEquiv a)))=z
  rw [LinearEquiv.symm_apply_apply,he,LinearEquiv.apply_symm_apply]

/-- Actual deletion exactness for every iterated link in a robust-conic complex.
This uses the elementary support cutoff `supportBound` (not a connectivity theorem such as
Barmak's). -/
theorem robust_link_deletion_exact (S : Set (Finset α))
    (hS : ∀ s∈S, ∀ t⊆s, t∈S) (D d : ℕ) (hd : d≤D)
    (h : RobustConic S (supportBound (2*D)+D) (2*D+3))
    (T : Finset α) (hT : T.card≤D-d) (Q : Finset α) (hQ : Q.card≤2*d+1)
    (p : ℕ) (hp : p≤2*d) :
    DegreeExact (F:=F) (deletion (Link S T) Q) p := by
  have hcut := supportBound_mono (by omega : 2*d≤2*D)
  have hcone := link_deletion_conic S T Q (supportBound (2*D)+D) (2*D+3)
    (supportBound (2*d)) h (by omega) (by omega)
  exact conic_degree_exact _ (deletion_down _ _ (link_down S T hS)) p _
    (supportBound_mono hp) hcone

/-- Disjoint-support boundary expansion in every eligible link of an actual
robust-conic complex, without a deletion-exactness hypothesis. -/
theorem robust_disjoint_boundary_expansion (S : Set (Finset α))
    (hS : ∀ s∈S, ∀ t⊆s, t∈S) (D d : ℕ) (hd : d≤D)
    (h : RobustConic S (supportBound (2*D)+D) (2*D+3))
    (T : Finset α) (hT : T.card≤D-d)
    (z : PairChains F α) (hz : z ∈ disjointDegree (Link S T) d d)
    (hx : horizontal z=0) (hy : vertical z=0) :
    ∃ b ∈ disjointDegree (Link S T) (d+1) (d+1), ∀ s t : Finset α,
      z s t = ∑ A : Finset α, ∑ C : Finset α,
        b A C * bdFace F A s * bdFace F C t := by
  exact disjoint_boundary_expansion _ (link_down S T hS) d
    (fun Q _ hQ p hp => robust_link_deletion_exact S hS D d hd h T hT Q hQ p hp)
    z hz hx hy

end TopComb.ExteriorRank
