module

public import TopComb.Evasive.FourFifths.ThreePartition
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open Set TopComb
namespace TopComb.Evasive.FourFifths.Three
set_option maxHeartbeats 1200000

theorem clique_mono {V:Type} {S T:Set V} (h:S⊆T) : clique S⊆clique T :=
  fun _ he x hx=>h (he x hx)

theorem cross_mono {V:Type} {S T U W:Set V} (hS:S⊆U) (hT:T⊆W) : cross S T⊆cross U W := by
  rintro _ ⟨x,hx,y,hy,hxy⟩; exact ⟨x,hS hx,y,hT hy,hxy⟩

theorem reject_sub {V:Type} (f:GraphProperty V) {S T:Set (PotentialEdge V)} (h:S⊆T)
    (ht:f.value T=false) : f.value S=false := by
  have he:=f.mono h
  rw [ht] at he
  cases hs:f.value S
  · rfl
  · rw [hs] at he; exact False.elim ((by decide:¬true≤false) he)

theorem match_two_sets {V:Type} [Finite V] (C A C' A':Set V)
    (hd:Disjoint C A) (hd':Disjoint C' A') (hc:C.ncard=C'.ncard) (ha:A.ncard=A'.ncard) :
    ∃ e:Equiv.Perm V,e '' C=C' ∧ e '' A=A' := by
  classical
  obtain ⟨ec⟩ : Nonempty (C≃C') := Finite.card_eq.mp (by simpa using hc)
  obtain ⟨ea⟩ : Nonempty (A≃A') := Finite.card_eq.mp (by simpa using ha)
  have hb : ((C∪A)ᶜ:Set V).ncard=((C'∪A')ᶜ:Set V).ncard := by
    rw [Set.ncard_compl,Set.ncard_compl,Set.ncard_union_eq hd,Set.ncard_union_eq hd',hc,ha]
  obtain ⟨eb⟩ : Nonempty (((C∪A)ᶜ:Set V)≃((C'∪A')ᶜ:Set V)) := Finite.card_eq.mp (by simpa using hb)
  let e := (partitionEquiv C A hd).symm.trans (threeEquiv C' A' hd' ec ea eb)
  have h1 := threeEquiv_c C A hd (Equiv.refl C) (Equiv.refl A) (Equiv.refl ((C∪A)ᶜ:Set V))
  have he : threeEquiv C A hd (Equiv.refl C) (Equiv.refl A) (Equiv.refl ((C∪A)ᶜ:Set V))=partitionEquiv C A hd := by
    ext x; rcases x with x|⟨x|x⟩ <;> rfl
  rw [he] at h1
  have h2 := threeEquiv_a C A hd (Equiv.refl C) (Equiv.refl A) (Equiv.refl ((C∪A)ᶜ:Set V))
  rw [he] at h2
  refine ⟨e,?_ ,?_⟩
  · rw [←h1,Set.image_image]
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact threeEquiv_c C' A' hd' ec ea eb
  · rw [←h2,Set.image_image]
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact threeEquiv_a C' A' hd' ec ea eb

theorem cross_split {V:Type} (C A:Set V) (hd:Disjoint C A) :
    cross A Aᶜ = cross A ((C∪A)ᶜ) ∪ cross C A := by
  rw [cross_symm C A,←cross_union_right]
  have he : (C∪A)ᶜ∪C=Aᶜ := by
    ext x; simp only [Set.mem_union,Set.mem_compl_iff]
    have hh : ¬(x∈C ∧ x∈A) := fun h=>disjoint_left.mp hd h.1 h.2
    tauto
  rw [he]

theorem three_clique_cut_compl {V:Type} (C A:Set V) (hd:Disjoint C A) :
    (cross A Aᶜ ∪ (clique ((C∪A)ᶜ)∪clique C))ᶜ =
      clique A∪cross ((C∪A)ᶜ) C := by
  ext e
  obtain ⟨x,y,hxy,rfl⟩:=edge_cases e
  simp only [Set.mem_union,Set.mem_compl_iff,clique_pair,cross_pair]
  have hx : ¬(x∈C ∧ x∈A) := fun h=>disjoint_left.mp hd h.1 h.2
  have hy : ¬(y∈C ∧ y∈A) := fun h=>disjoint_left.mp hd h.1 h.2
  tauto

theorem swap_small_clique {V:Type} [Finite V] (f:GraphProperty V) (C A B:Set V)
    (hCA:Disjoint C A) (hBA:Disjoint B A) (hbc:B.ncard≤C.ncard)
    (h:f.value (cross A Aᶜ∪clique C)=false) :
    f.value (cross A Aᶜ∪clique B)=false := by
  obtain ⟨C',hsub,_,hcard⟩:=Set.exists_subset_ncard_eq hbc
  have h' := reject_sub f (Set.union_subset_union_right _ (clique_mono hsub)) h
  obtain ⟨e,hA,hB⟩ := match_two_sets A C' A B
    (disjoint_of_subset_left hsub hCA).symm hBA.symm rfl (by rw [hcard])
  have he := f.invariant e (cross A Aᶜ∪clique C')
  rw [Set.image_union,cross_image,clique_image,image_compl_equiv,hA,hB,h'] at he
  exact he

/-- The finite arithmetic combination. The five-block input hypotheses are exact graph statements
    to be discharged by the independent five-block formalization. -/
theorem arithmetic_core {V:Type} [Finite V] (f:GraphProperty V) {n a s c η k p t:ℕ}
    (hf:DecidesWithin f k) (hn:Nat.card V=n)
    (ha:a≥2) (hs:s≥2) (hη:η≤1) (hsum:n+η=a+s+c)
    (ha5:5*a≤n) (ha6:n≤6*a) (hs5:5*s≤n) (hs6:n≤6*s)
    (hp:p.Prime) (ht:t≠0) (hc:c=p^t)
    (hk:k<W n c)
    (small : ∀ T:Set V, T.ncard≤5*a →
      f.value (clique T)=false ∧ f.dual.value (clique T)=false)
    (cutA : ∀ T:Set V, T.ncard=a → f.value (cross T Tᶜ)=false)
    (cutS : ∀ T:Set V, T.ncard=s → f.dual.value (cross T Tᶜ)=false) : False := by
  classical
  let b:=s-η
  have hbpos : 0<b := by dsimp [b]; omega
  have hpart : a+b+c=n := by dsimp [b]; omega
  have hba : b≤c := by omega
  have hac : a≤c := by omega
  have hc5 : c≤5*a := by omega
  have hnc5 : n-c≤5*a := by omega
  obtain ⟨C,hCU,_,hCc⟩:=Set.exists_subset_ncard_eq (s:=(Set.univ : Set V)) (k:=c) (by rw [Set.ncard_univ,hn]; omega)
  have hCcompl : Cᶜ.ncard=n-c := by rw [Set.ncard_compl,hn,hCc]
  obtain ⟨A,hAC,_,hAa⟩:=Set.exists_subset_ncard_eq (s:=Cᶜ) (k:=a) (by rw [hCcompl]; omega)
  have hCA : Disjoint C A := disjoint_left.mpr (fun x hx ha => hAC ha hx)
  let B:=(C∪A)ᶜ
  have hBb : B.ncard=b := by
    change ((C∪A)ᶜ:Set V).ncard=b
    rw [Set.ncard_compl,Set.ncard_union_eq hCA,hn,hCc,hAa]
    omega
  have hCne : Cᶜ.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hCcompl]; omega)
  have hAne : A.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hAa]; omega)
  have hBne : B.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hBb]; omega)
  have hCAcard : Nat.card C=c := by simpa using hCc
  have hcl := small C (by rwa [hCc])
  have hclc := small Cᶜ (by rwa [hCcompl])
  obtain ⟨hcut,hdis⟩ := automatic_on f hf hn hp ht hc C hCAcard hCne hk hcl.1 hclc.1 hcl.2 hclc.2
  have hcutA := cutA A hAa
  have hfirst := add_on f hf hn hp ht hc C A hCA hCAcard hAne hBne hk hcut hdis false false true
  simp only [fixedOn,pick,Bool.false_eq_true,ite_false,ite_true,Set.empty_union] at hfirst
  change f.value (cross A B∪cross C A)=f.value (cross A B∪(clique C∪cross C A)) at hfirst
  have hcs := cross_split C A hCA
  change cross A Aᶜ=cross A B∪cross C A at hcs
  have hCadd : f.value (cross A Aᶜ∪clique C)=false := by
    rw [hcs] at hcutA ⊢
    rw [hfirst] at hcutA
    simpa only [Set.union_assoc,Set.union_comm,Set.union_left_comm] using hcutA
  have hBA : Disjoint B A := disjoint_left.mpr (fun x hx ha => hx (Or.inr ha))
  have hBadd := swap_small_clique f C A B hCA hBA (by rw [hBb,hCc]; exact hba) hCadd
  have hsecond := add_on f hf hn hp ht hc C A hCA hCAcard hAne hBne hk hcut hdis false true true
  have hs' : fixedOn A B false true true=clique B∪cross A B := by simp [fixedOn,pick]
  change f.value (fixedOn A B false true true∪cross C A)=
    f.value (fixedOn A B false true true∪(clique C∪cross C A)) at hsecond
  rw [hs'] at hsecond
  have hsecond' : f.value ((clique B∪cross A B)∪cross C A)=false := by
    rw [hcs] at hBadd
    simpa only [Set.union_assoc,Set.union_comm,Set.union_left_comm] using hBadd
  rw [hsecond] at hsecond'
  have hjoin : f.value (cross A Aᶜ ∪ (clique B∪clique C))=false := by
    rw [hcs]
    simpa only [Set.union_assoc,Set.union_comm,Set.union_left_comm] using hsecond'
  have haccept : f.dual.value (clique A∪cross B C)=true := by
    rw [←three_clique_cut_compl C A hCA]
    change Bool.not (f.value _) = true
    rw [compl_compl,hjoin]; rfl
  obtain ⟨Q,hQA,_,hQη⟩ := Set.exists_subset_ncard_eq (s:=A) (k:=η) (by rw [hAa]; omega)
  obtain ⟨D,hDC,_,hDa⟩ := Set.exists_subset_ncard_eq (s:=C) (k:=a-η) (by rw [hCc]; omega)
  let S:=B∪Q
  let C':=(A\Q)∪(C\D)
  have hBQ : Disjoint B Q := hBA.mono_right hQA
  have hSs : S.ncard=s := by
    change (B∪Q).ncard=s
    rw [Set.ncard_union_eq hBQ,hBb,hQη]
    dsimp [b]; omega
  have hd' : Disjoint C' S := by
    apply disjoint_left.mpr
    intro x hx hy
    change (x∈A\Q ∨ x∈C\D) at hx
    change (x∈B ∨ x∈Q) at hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact hBA.le_bot ⟨hy,hx.1⟩
    · exact hx.2 hy
    · exact hy (Or.inl hx.1)
    · exact disjoint_left.mp hCA hx.1 (hQA hy)
  have hCc' : C'.ncard=c := by
    change ((A\Q)∪(C\D)).ncard=c
    rw [Set.ncard_union_eq (hCA.symm.mono Set.sdiff_subset Set.sdiff_subset),
      Set.ncard_sdiff hQA,Set.ncard_sdiff hDC,hAa,hQη,hCc,hDa]
    omega
  have hD : (C'∪S)ᶜ=D := by
    ext x
    change ¬((x∈A\Q ∨ x∈C\D) ∨ (x∈B ∨ x∈Q)) ↔ x∈D
    have h1 : x∈Q → x∈A := fun hx=>hQA hx
    have h2 : x∈D → x∈C := fun hx=>hDC hx
    have h3 : ¬(x∈C ∧ x∈A) := fun h=>disjoint_left.mp hCA h.1 h.2
    have h4 : x∈B ↔ ¬(x∈C ∨ x∈A) := Iff.rfl
    simp only [Set.mem_sdiff] at *
    tauto
  have hSne : S.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hSs]; omega)
  have hDne : ((C'∪S)ᶜ:Set V).Nonempty := by
    rw [hD]; exact (Set.ncard_pos (Set.toFinite _)).mp (by rw [hDa]; omega)
  have hCcompl' : C'ᶜ.ncard=n-c := by rw [Set.ncard_compl,hn,hCc']
  have hCne' : C'ᶜ.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hCcompl']; omega)
  have hCcard' : Nat.card C'=c := by simpa using hCc'
  have hi := small C' (by rwa [hCc'])
  have hj := small C'ᶜ (by rwa [hCcompl'])
  obtain ⟨hcut',hdis'⟩ := automatic_on f.dual hf.dual hn hp ht hc C' hCcard' hCne' hk hi.2 hj.2
    (by rw [dual_dual_value]; exact hi.1) (by rw [dual_dual_value]; exact hj.1)
  have hcutS := cutS S hSs
  have hthird := add_on f.dual hf.dual hn hp ht hc C' S hd' hCcard' hSne hDne hk hcut' hdis' false false true
  simp only [fixedOn,pick,Bool.false_eq_true,ite_false,ite_true,Set.empty_union] at hthird
  change f.dual.value (cross S (C'∪S)ᶜ∪cross C' S)=
    f.dual.value (cross S (C'∪S)ᶜ∪(clique C'∪cross C' S)) at hthird
  have hcs' := cross_split C' S hd'
  rw [hcs',hthird] at hcutS
  have hreject : f.dual.value (cross S Sᶜ∪clique C')=false := by
    rw [hcs']
    simpa only [Set.union_assoc,Set.union_comm,Set.union_left_comm] using hcutS
  have hSC : C⊆Sᶜ := by
    intro x hx hy
    change (x∈B ∨ x∈Q) at hy
    rcases hy with hy|hy
    · exact hy (Or.inl hx)
    · exact disjoint_left.mp hCA hx (hQA hy)
  have hAC' : A\Q⊆C' := Set.subset_union_left
  have hQ : Q⊆S := Set.subset_union_right
  have hC'S : C'⊆Sᶜ := fun x hx hs=>disjoint_left.mp hd' hx hs
  have hK : clique A⊆cross S Sᶜ∪clique C' := by
    intro e he
    obtain ⟨x,y,hxy,rfl⟩ := edge_cases e
    obtain ⟨hx,hy⟩ := (clique_pair A hxy).mp he
    rw [Set.mem_union,cross_pair,clique_pair]
    by_cases hxQ:x∈Q <;> by_cases hyQ:y∈Q
    · exact False.elim (hxy (((Set.ncard_le_one_iff (Set.toFinite Q)).mp (by rw [hQη]; exact hη)) hxQ hyQ))
    · exact Or.inl (Or.inl ⟨hQ hxQ,hC'S (hAC' ⟨hy,hyQ⟩)⟩)
    · exact Or.inl (Or.inr ⟨hQ hyQ,hC'S (hAC' ⟨hx,hxQ⟩)⟩)
    · exact Or.inr ⟨hAC' ⟨hx,hxQ⟩,hAC' ⟨hy,hyQ⟩⟩
  have hCross : cross B C⊆cross S Sᶜ∪clique C' :=
    (cross_mono Set.subset_union_left hSC).trans Set.subset_union_left
  have hfals := reject_sub f.dual (Set.union_subset hK hCross) hreject
  rw [haccept] at hfals
  contradiction

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.clique_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.clique_mono
/-- info: 'TopComb.Evasive.FourFifths.Three.cross_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cross_mono
/-- info: 'TopComb.Evasive.FourFifths.Three.reject_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.reject_sub
/-- info: 'TopComb.Evasive.FourFifths.Three.match_two_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.match_two_sets
/-- info: 'TopComb.Evasive.FourFifths.Three.cross_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cross_split
/-- info: 'TopComb.Evasive.FourFifths.Three.three_clique_cut_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.three_clique_cut_compl
/-- info: 'TopComb.Evasive.FourFifths.Three.swap_small_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.swap_small_clique
/-- info: 'TopComb.Evasive.FourFifths.Three.arithmetic_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.arithmetic_core
