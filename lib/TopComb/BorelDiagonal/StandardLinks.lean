module

public import TopComb.BorelDiagonal.LinkBridge
public import TopComb.BorelDiagonal.SetChainBridge
public import TopComb.BorelDiagonal.ColumnExact

/-!
# No full simplex maps into a mod-two homology manifold

`LinkHomologySphere T d` is the usual condition that the link of every nonempty face `S` of `T` is a
mod-two homology sphere of dimension `d - |S|` (augmented reduced homology zero below the top degree
and one-dimensional in the top degree); `SetChainLinkHomologySphere` is the same condition for
`TopComb.SetChain` chains (`TopComb.BorelDiagonal.linkHomologySphere_iff_setChain`). It implies the
normalized condition `LinkSphereHomology`
(`TopComb.BorelDiagonal.linkSphereHomology_of_homologySphere`), and therefore:

*  `TopComb.BorelDiagonal.diagonal_of_homologySphere`: a face family of dimension at most `d` with
  homology-sphere links carries a periodic diagonal class with value `1` at every vertex;
*  `TopComb.BorelDiagonal.no_full_simplex_homology_manifold`,
  `TopComb.BorelDiagonal.forbidden_simplex_homology_manifold`: there is no chain map from the
  augmented chains of the simplex with `d + 2` vertices to the augmented chains of a finite mod-two
  homology `d`-manifold that preserves dimensions and the empty face and sends disjoint faces to
  chains supported on pairwise disjoint faces.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical

namespace TopComb.BorelDiagonal
section StandardLinks

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Conventional augmented link sphere homology: zero reduced homology
below the top, and a one-dimensional space of top cycles. Compared with
LinkSphereHomology this does not designate any particular generator. -/
def LinkHomologySphere (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S∈T →
    (∀ n < d+1-S.card, ∀ z, FaceSupported (LinkFaces T S) n z → chainBd z=0 →
      ∃ y, FaceSupported (LinkFaces T S) (n+1) y ∧ chainBd y=z) ∧
    ∃ z, FaceSupported (LinkFaces T S) (d+1-S.card) z ∧ chainBd z=0 ∧ z≠0 ∧
      ∀ w, FaceSupported (LinkFaces T S) (d+1-S.card) w → chainBd w=0 →
        ∃ a : F, w=a • z

omit [Fintype V] in
theorem pureFaces_of_homologySphere (T : Set (Finset V)) (d : ℕ)
    (hb : FaceBound T d) (hL : LinkHomologySphere T d) : PureFaces T d := by
  intro S hS hs
  obtain ⟨z,hz,hδ,hne,hgen⟩ := (hL S hS hs).2
  have hsup : z.support.Nonempty := by
    by_contra he
    apply hne
    exact Finsupp.support_eq_empty.mp (not_nonempty_iff_eq_empty.mp he)
  obtain ⟨l,hl⟩ := hsup
  have h := hz l hl
  refine ⟨S∪l,h.1.2,subset_union_left,?_⟩
  rw [card_union_of_disjoint h.1.1,h.2]
  have := hb S hs
  omega

theorem zmod2_ne_zero_one (a : F) (h : a≠0) : a=1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

/-- The vertices whose addition to `S` gives a face of `T`. -/
def ridgeExtensions (T : Set (Finset V)) (S : Finset V) : Finset V :=
  (univ \ S).filter (fun a=>insert a S∈T)

theorem mem_ridgeExtensions (T : Set (Finset V)) (S : Finset V) (a : V) :
    a∈ridgeExtensions T S ↔ ({a} : Finset V)∈LinkFaces T S := by
  simp [ridgeExtensions,LinkFaces,disjoint_singleton_right]

/-- A one-dimensional reduced H_0 of a zero-dimensional link forces
exactly two vertices. Thus ridge parity follows from the conventional
sphere-homology assumption, without adding a pseudomanifold axiom. -/
theorem ridge_card_two (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hL : LinkHomologySphere T d) (S : Finset V) (hs : S.card=d) (hS : S∈T) :
    (ridgeExtensions T S).card=2 := by
  classical
  obtain ⟨z,hz,hδ,hne,hgen⟩ := (hL S (card_pos.mp (by omega)) hS).2
  have hcard : d+1-S.card=1 := by omega
  rw [hcard] at hz hgen
  have hsup : z.support.Nonempty := by
    by_contra he
    apply hne
    exact Finsupp.support_eq_empty.mp (not_nonempty_iff_eq_empty.mp he)
  obtain ⟨t,ht⟩ := hsup
  obtain ⟨a,rfl⟩ := card_eq_one.mp (hz t ht).2
  have ha := (mem_ridgeExtensions T S a).mpr (hz _ ht).1
  have haz : z {a}=1 := zmod2_ne_zero_one _ (Finsupp.mem_support_iff.mp ht)
  have haug0 : (∑ t∈z.support,z t)=0 := by
    have he := chainBd_aug z (fun t ht=> (hz t ht).2)
    rw [hδ] at he
    have h := congrArg (fun x : Chains V=>x ∅) he
    simpa [e,eq_comm] using h
  have hother : (ridgeExtensions T S).erase a |>.Nonempty := by
    by_contra h
    have hz' : ∀ t∈z.support, t={a} := by
      intro t ht'
      obtain ⟨b,rfl⟩ := card_eq_one.mp (hz t ht').2
      have hb := (mem_ridgeExtensions T S b).mpr (hz _ ht').1
      have hba : b=a := by
        by_contra he
        exact h ⟨b,mem_erase.mpr ⟨he,hb⟩⟩
      rw [hba]
    have hsum : (∑ t∈z.support,z t)=1 := by
      rw [Finset.sum_eq_single {a}]
      · exact haz
      · intro t ht' he
        exact (he (hz' t ht')).elim
      · intro he
        exact (he ht).elim
    rw [hsum] at haug0
    exact one_ne_zero haug0
  obtain ⟨b,hb⟩ := hother
  have hba := (mem_erase.mp hb).1
  have hb' := (mem_erase.mp hb).2
  have pair_eq (c : V) (hc : c∈ridgeExtensions T S) (hca : c≠a) :
      e ({a} : Finset V)+e {c}=z := by
    let w : Chains V := e {a}+e {c}
    have hsupp : FaceSupported (LinkFaces T S) 1 w := by
      intro t ht'
      have hn := Finsupp.mem_support_iff.mp ht'
      by_cases hta : t={a}
      · subst t
        exact ⟨(mem_ridgeExtensions T S a).mp ha,by simp⟩
      · by_cases htc : t={c}
        · subst t
          exact ⟨(mem_ridgeExtensions T S c).mp hc,by simp⟩
        · exfalso
          apply hn
          simp [w,e,Ne.symm hta,Ne.symm htc]
    have hb0 : chainBd w=0 := by
      simp only [w,map_add,chainBd_vertex]
      have h : (e (∅ : Finset V)+e ∅ : Chains V)=0 := by
        ext t
        simp [Finsupp.add_apply,sum_self_zmod2]
      exact h
    obtain ⟨r,hr⟩ := hgen w hsupp hb0
    have hn : w≠0 := by
      intro hw
      have he := congrArg (fun x : Chains V=>x {a}) hw
      simp [w,e,hca] at he
    have hr1 : r=1 := zmod2_ne_zero_one r (fun he=>hn (by rw [hr,he,zero_smul]))
    rwa [hr1,one_smul] at hr
  have hR : ridgeExtensions T S={a,b} := by
    ext c
    constructor
    · intro hc
      by_cases hca : c=a
      · simp [hca]
      · by_cases hcb : c=b
        · simp [hcb]
        · have he := (pair_eq b hb' hba).trans (pair_eq c hc hca).symm
          have hev := congrArg (fun x : Chains V=>x {b}) he
          simp [e,hba.symm,hcb] at hev
    · intro hc
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl
      · exact ha
      · exact hb'
  rw [hR,card_insert_of_notMem (by simpa using hba.symm),card_singleton]

theorem evenRidges_of_homologySphere (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hT : ClosedFaces T) (hL : LinkHomologySphere T d) : EvenRidges T d := by
  intro S hs
  by_cases hS : S∈T
  · have h := ridge_card_two T d hd hL S hs hS
    rw [← sum_filter]
    change (∑ a ∈ ridgeExtensions T S, (1 : F))=0
    simp [h,show (2 : F)=0 by decide]
  · apply sum_eq_zero
    intro a ha
    rw [ite_eq_right (show insert a S∉T from fun h => hS (hT _ h _ (subset_insert _ _)))]

omit [Fintype V] in
theorem oneEval_indicator (t : Finset V) (z : Chains V) :
    oneEval (fun s=>if s=t then (1 : F) else 0) z=z t := by
  classical
  unfold oneEval
  rw [Finsupp.linearCombination_apply]
  simp only [Finsupp.sum,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases h : t∈z.support
  · simp [h]
  · simp [h,Finsupp.notMem_support_iff.mp h]

theorem localTopCycle_closed (T : Set (Finset V)) (d : ℕ) (_hd : 0<d)
    (hT : ClosedFaces T) (hEven : EvenRidges T d) (S : Finset V) :
    localBd T S d (localTopCycle T S d)=0 := by
  ext t
  by_cases hlocal : LocalFace T S d t
  · let f : Finset V → F := fun s=>if s=t then 1 else 0
    have hf : OneSupport S f := by
      intro s hs
      unfold f
      split
      · rename_i he
        exact (hs (he.symm ▸ hlocal.2.1)).elim
      · rfl
    have h := eval_localBd T hT S d f hf (localTopCycle T S d)
      (localTopCycle_supported T S d)
    have hz : OneSupport S (oneDelta f) := by
      intro s hs
      unfold oneDelta
      apply sum_eq_zero
      intro a ha
      exact hf _ (fun h=>hs (h.trans (erase_subset _ _)))
    rw [eval_topCycle T S d _ hz,oneTrace_delta_zero T d hEven f] at h
    rwa [oneEval_indicator] at h
  · have h := localBd_supported T S d (localTopCycle T S d)
    exact Finsupp.notMem_support_iff.mp (fun hs=>hlocal (h t hs))

theorem linkTopCycle_ne_zero (T : Set (Finset V)) (d : ℕ) (S : Finset V)
    (h : PureFaces T d) (hS : S.Nonempty) (hs : S∈T) :
    linkTopCycle T S d≠0 := by
  obtain ⟨τ,hτ,hsub,hcard⟩ := h S hS hs
  have hl : τ\S∈LinkFaces T S ∧ (τ\S).card=d+1-S.card := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact Finset.disjoint_left.mpr (fun a ha hb=>(mem_sdiff.mp hb).2 ha)
    · rw [union_sdiff_of_subset hsub]
      exact hτ
    · rw [card_sdiff_of_subset hsub,hcard]
  intro hz
  have he := congrArg (fun z : Chains V=>z (τ\S)) hz
  unfold linkTopCycle at he
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single (τ\S)] at he
  · simp [e] at he
  · intro l hl' hne
    simp [e,hne]
  · intro hnot
    exact (hnot (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hl⟩)).elim

theorem linkSphereHomology_of_homologySphere (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hL : LinkHomologySphere T d) :
    LinkSphereHomology T d := by
  have hpure := pureFaces_of_homologySphere T d hb hL
  have hEven := evenRidges_of_homologySphere T d hd hT hL
  intro S hS hs
  obtain ⟨hbelow,z,hz,hδ,hne,hgen⟩ := hL S hS hs
  have htopδ : chainBd (linkTopCycle T S d)=0 := by
    rw [← strip_localTopCycle T S d (hb S hs),
      ← strip_localBd T hT S d _ (localTopCycle_supported T S d),
      localTopCycle_closed T d hd hT hEven S,map_zero]
  have htopne := linkTopCycle_ne_zero T d S hpure hS hs
  have htopsupp : FaceSupported (LinkFaces T S) (d+1-S.card) (linkTopCycle T S d) := by
    rw [← strip_localTopCycle T S d (hb S hs)]
    exact strip_support (localTopCycle_supported T S d)
  obtain ⟨a,ha⟩ := hgen _ htopsupp htopδ
  have ha1 := zmod2_ne_zero_one a (fun he=>htopne (by rw [ha,he,zero_smul]))
  rw [ha1,one_smul] at ha
  refine ⟨hbelow,?_,htopδ,htopne⟩
  intro w hw hδw
  rw [ha]
  exact hgen w hw hδw

omit [Fintype V] [LinearOrder V] in
theorem faceSupported_iff_setChain_supp (L : Set (Finset V)) (n : ℕ) (z : Chains V) :
    FaceSupported L n z ↔ TopComb.SetChain.supp F L n z := by
  rw [TopComb.SetChain.supp_iff]
  simp [FaceSupported,Finsupp.mem_support_iff]

/-- Same conventional link condition using actual TopComb.SetChain
supported augmented chains and alternating boundaries. -/
def SetChainLinkHomologySphere (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S∈T →
    (∀ n < d+1-S.card, ∀ z, TopComb.SetChain.supp F (LinkFaces T S) n z →
      TopComb.SetChain.bd F z=0 →
      ∃ y, TopComb.SetChain.supp F (LinkFaces T S) (n+1) y ∧ TopComb.SetChain.bd F y=z) ∧
    ∃ z, TopComb.SetChain.supp F (LinkFaces T S) (d+1-S.card) z ∧
      TopComb.SetChain.bd F z=0 ∧ z≠0 ∧
      ∀ w, TopComb.SetChain.supp F (LinkFaces T S) (d+1-S.card) w →
        TopComb.SetChain.bd F w=0 → ∃ a : F, w=a • z

omit [Fintype V] in
theorem linkHomologySphere_iff_setChain (T : Set (Finset V)) (d : ℕ) :
    LinkHomologySphere T d ↔ SetChainLinkHomologySphere T d := by
  simp only [LinkHomologySphere,SetChainLinkHomologySphere,faceSupported_iff_setChain_supp,
    chainBd_eq_setChain_bd]

omit [Fintype V] in
/-- Zero-dimensional target endpoint, requiring only the dimension
bound, not any local sphere assumptions. -/
theorem diagonal_dim_zero (T : Set (Finset V)) (hb : FaceBound T 0) :
    ∃ u, DiagonalData T u 0 := by
  let f : Cochain V := fun s t=>if s=t ∧ s.card=1 then 1 else 0
  let u : ℕ → Cochain V := fun _=>f
  refine ⟨u,?_,?_,?_,?_⟩
  · intro i hi s hs t ht hd
    unfold u f
    split
    · rename_i he
      have h := card_pos.mp (show 0<s.card by omega)
      obtain ⟨v,hv⟩ := h
      exact (Finset.disjoint_left.mp hd hv (he.1 ▸ hv)).elim
    · rfl
  · intro s hs t ht
    unfold u delta f
    have h1 : (∑ x ∈ s, if s.erase x=t ∧ (s.erase x).card=1 then (1 : F) else 0)=0 := by
      apply sum_eq_zero
      intro x hx
      have h := card_erase_of_mem hx
      have hc := hb s hs
      have hc' : (s.erase x).card≠1 := by omega
      simp [hc']
    have h2 : (∑ y ∈ t, if s=t.erase y ∧ s.card=1 then (1 : F) else 0)=0 := by
      apply sum_eq_zero
      intro y hy
      have h := card_erase_of_mem hy
      have hc := hb t ht
      apply ite_eq_right
      intro he
      rw [← he.1,he.2] at h
      omega
    rw [h1,h2,add_zero]
  · intro i hi
    omega
  · intro v hv
    simp [u,f]

/-- Construct actual finite diagonal cochains for every dimension, from
conventional mod-two homology-sphere links; no diagonal class,
intersection form, or product exactness is an input. -/
theorem diagonal_of_homologySphere (T : Set (Finset V)) (d : ℕ)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hL : LinkHomologySphere T d) :
    ∃ u, DiagonalData T u d := by
  by_cases hd : d=0
  · subst d
    exact diagonal_dim_zero T hb
  · have hd' : 0<d := by omega
    have hS := linkSphereHomology_of_homologySphere T d hd' hT hb hL
    have hPure := pureFaces_of_links T d hb hS
    have hEven := evenRidges_of_links T d hd' hT hS
    have hLoc := localHomology_of_links T d hT hb hS
    exact diagonal_of_columns T d hd' hT hb (pureVertices_of_faces T d hPure) hEven
      (LocalProduct.columnExact_of_localHomology T d hT hb hEven hLoc
        (fun S hs hn=>hPure S hn hs))

variable {W : Type*} [LinearOrder W] [Fintype W]

/-- Forbidden full (d+1)-simplex in a finite closed mod-two homology
d-manifold triangulation: no augmentation-preserving, degree-preserving,
disjoint-support chain map into its ordinary augmented simplicial chains.
The local sphere assumptions are in actual TopComb.SetChain terminology.
Includes d=0. -/
theorem no_full_simplex_homology_manifold
    {T : Set (Finset W)} {d : ℕ} (hc : d+2≤Fintype.card V)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hL : SetChainLinkHomologySphere T d)
    {a : Chains V →ₗ[F] Chains W}
    (ha : ∀ x, TopComb.SetChain.bd F (a x)=a (TopComb.SetChain.bd F x))
    (hgrade : ∀ s, TopComb.SetChain.supp F T s.card (a (e s)))
    (hemp : a (e ∅)=e ∅) (hdis : AlmostDisjoint a) : False := by
  obtain ⟨u,hu⟩ := diagonal_of_homologySphere T d hT hb
    ((linkHomologySphere_iff_setChain T d).mpr hL)
  obtain ⟨v,b,B,hv,hb',hvb,hBc⟩ := source_labels d hc
  exact no_full_simplex_of_diagonalData (chainMap_of_setChain ha) (supportedMap_of_setChain hgrade)
    hdis (augmentedVertices_of_setChain ha hgrade hemp) hu v b B hv hb' hvb hBc

/-- Explicit dimension-dependent forbidden simplex, on d+2 labels. -/
theorem forbidden_simplex_homology_manifold
    {T : Set (Finset W)} (d : ℕ)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hL : SetChainLinkHomologySphere T d) :
    ¬ ∃ a : Chains (Fin (d+2)) →ₗ[F] Chains W,
      (∀ x, TopComb.SetChain.bd F (a x)=a (TopComb.SetChain.bd F x)) ∧
      (∀ s, TopComb.SetChain.supp F T s.card (a (e s))) ∧
      a (e ∅)=e ∅ ∧ AlmostDisjoint a := by
  rintro ⟨a,ha,hgrade,hemp,hdis⟩
  exact no_full_simplex_homology_manifold (by simp [Fintype.card_fin]) hT hb hL ha hgrade hemp hdis

end StandardLinks

end TopComb.BorelDiagonal
