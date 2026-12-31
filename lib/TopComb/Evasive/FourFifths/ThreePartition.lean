module

public import TopComb.Evasive.FourFifths.ThreeEuler

@[expose] public section

noncomputable section
open Set TopComb
namespace TopComb.Evasive.FourFifths.Three

def W (n c : ℕ) : ℕ := c.choose 2+c*(n-c)

def partitionMap {V:Type} (C A : Set V) : Vert C A ((C∪A)ᶜ : Set V) → V
  | .inl x=>x.val
  | .inr (.inl x)=>x.val
  | .inr (.inr x)=>x.val

theorem partition_bijective {V:Type} (C A:Set V) (hCA:Disjoint C A) :
    Function.Bijective (partitionMap C A) := by
  constructor
  · intro x y h
    rcases x with x|⟨x|x⟩ <;> rcases y with y|⟨y|y⟩ <;> simp only [partitionMap] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (disjoint_left.mp hCA x.prop (by rw [h]; exact y.prop))
    · exact False.elim (y.prop (Or.inl (by rw [← h]; exact x.prop)))
    · exact False.elim (disjoint_left.mp hCA (by rw [h]; exact y.prop) x.prop)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
    · exact False.elim (y.prop (Or.inr (by rw [← h]; exact x.prop)))
    · exact False.elim (x.prop (Or.inl (by rw [h]; exact y.prop)))
    · exact False.elim (x.prop (Or.inr (by rw [h]; exact y.prop)))
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)
  · intro x
    by_cases hc:x∈C
    · exact ⟨.inl ⟨x,hc⟩,rfl⟩
    by_cases ha:x∈A
    · exact ⟨.inr (.inl ⟨x,ha⟩),rfl⟩
    · exact ⟨.inr (.inr ⟨x,by simp [hc,ha]⟩),rfl⟩

def partitionEquiv {V:Type} (C A:Set V) (hCA:Disjoint C A) :
    Vert C A ((C∪A)ᶜ : Set V) ≃ V :=
  Equiv.ofBijective (partitionMap C A) (partition_bijective C A hCA)

def threeEquiv {V C' A' B':Type} (C A:Set V) (hd:Disjoint C A)
    (ec:C'≃C) (ea:A'≃A) (eb:B'≃((C∪A)ᶜ:Set V)) : Vert C' A' B' ≃ V :=
  (Equiv.sumCongr ec (Equiv.sumCongr ea eb)).trans (partitionEquiv C A hd)

theorem threeEquiv_c {V C' A' B':Type} (C A:Set V) (hd:Disjoint C A)
    (ec:C'≃C) (ea:A'≃A) (eb:B'≃((C∪A)ᶜ:Set V)) :
    threeEquiv C A hd ec ea eb '' cSet C' A' B'=C := by
  rw [cSet,←Set.range_comp]
  change Set.range (fun x => (ec x).val)=C
  ext x
  constructor
  · rintro ⟨z,rfl⟩; exact (ec z).prop
  · intro hx
    obtain ⟨z,hz⟩ := ec.surjective ⟨x,hx⟩
    exact ⟨z,congrArg Subtype.val hz⟩

theorem threeEquiv_a {V C' A' B':Type} (C A:Set V) (hd:Disjoint C A)
    (ec:C'≃C) (ea:A'≃A) (eb:B'≃((C∪A)ᶜ:Set V)) :
    threeEquiv C A hd ec ea eb '' aSet C' A' B'=A := by
  rw [aSet,←Set.range_comp]
  change Set.range (fun x => (ea x).val)=A
  ext x
  constructor
  · rintro ⟨z,rfl⟩; exact (ea z).prop
  · intro hx
    obtain ⟨z,hz⟩ := ea.surjective ⟨x,hx⟩
    exact ⟨z,congrArg Subtype.val hz⟩

theorem threeEquiv_b {V C' A' B':Type} (C A:Set V) (hd:Disjoint C A)
    (ec:C'≃C) (ea:A'≃A) (eb:B'≃((C∪A)ᶜ:Set V)) :
    threeEquiv C A hd ec ea eb '' bSet C' A' B'=(C∪A)ᶜ := by
  rw [bSet,←Set.range_comp]
  change Set.range (fun x => (eb x).val)=(C∪A)ᶜ
  ext x
  constructor
  · rintro ⟨z,rfl⟩; exact (eb z).prop
  · intro hx
    obtain ⟨z,hz⟩ := eb.surjective ⟨x,hx⟩
    exact ⟨z,congrArg Subtype.val hz⟩

theorem image_compl_equiv {V W:Type} (e:V≃W) (S:Set V) :
    e '' Sᶜ=(e '' S)ᶜ := by
  ext x
  obtain ⟨y,rfl⟩:=e.surjective x
  simp

theorem transfer_dual_value {V W:Type} (e:V≃W) (f:GraphProperty W) (S:Set (PotentialEdge V)) :
    (f.transfer e).dual.value S=f.dual.value (potentialEdgeEquiv e '' S) := by
  change Bool.not (f.value (potentialEdgeEquiv e '' Sᶜ)) =
    Bool.not (f.value ((potentialEdgeEquiv e '' S)ᶜ))
  rw [image_compl_equiv]

theorem partition_card {V:Type} [Finite V] (C A:Set V) (hd:Disjoint C A) :
    Nat.card V=Nat.card C+Nat.card A+Nat.card ((C∪A)ᶜ:Set V) := by
  rw [←Nat.card_congr (partitionEquiv C A hd),Nat.card_sum,Nat.card_sum,add_assoc]

theorem pick_image {V W:Type} (e:V≃W) (b:Bool) (S:Set (PotentialEdge V)) :
    potentialEdgeEquiv e '' pick b S=pick b (potentialEdgeEquiv e '' S) := by
  cases b <;> simp [pick]

def fixedOn {V:Type} (A B:Set V) (i j l:Bool) : Set (PotentialEdge V) :=
  pick i (clique A) ∪ (pick j (clique B) ∪ pick l (cross A B))

theorem fixedOn_image {V C' A' B':Type} (C A:Set V) (hd:Disjoint C A)
    (ec:C'≃C) (ea:A'≃A) (eb:B'≃((C∪A)ᶜ:Set V)) (i j l:Bool) :
    potentialEdgeEquiv (threeEquiv C A hd ec ea eb) '' fixedSet C' A' B' i j l =
      fixedOn A (C∪A)ᶜ i j l := by
  simp only [fixedSet,fixedOn,Set.image_union,pick_image,clique_image,cross_image,threeEquiv_a,threeEquiv_b]

theorem add_on {V:Type} [Finite V] (f:GraphProperty V) {n c p t k:ℕ}
    (hf:DecidesWithin f k) (hn:Nat.card V=n) (hp:p.Prime) (ht:t≠0) (hc:c=p^t)
    (C A:Set V) (hd:Disjoint C A) (hC:Nat.card C=c)
    (hA:A.Nonempty) (hB:((C∪A)ᶜ:Set V).Nonempty)
    (hk:k<W n c)
    (hcut:f.value (cross C Cᶜ)=true)
    (hdis:f.value (clique C∪clique Cᶜ)=false) (i j l:Bool) :
    f.value (fixedOn A (C∪A)ᶜ i j l∪cross C A)=
      f.value (fixedOn A (C∪A)ᶜ i j l∪(clique C∪cross C A)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p t
  have hcard : Nat.card F = p^t := GaloisField.card p t ht
  let : Finite F := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
  obtain ⟨ec⟩ : Nonempty (F≃C) := Finite.card_eq.mp (hcard.trans (hc.symm.trans hC.symm))
  let : Nonempty A := hA.to_subtype
  let : Nonempty ((C∪A)ᶜ : Set V) := hB.to_subtype
  let e := threeEquiv C A hd ec (Equiv.refl A) (Equiv.refl _)
  have h_card := partition_card C A hd
  have hsum : Nat.card A+Nat.card ((C∪A)ᶜ:Set V)=n-c := by omega
  have hk' : k < (Nat.card F).choose 2 + Nat.card F*(Nat.card A+Nat.card ((C∪A)ᶜ:Set V)) := by
    rw [hcard,←hc,hsum]; exact hk
  have eC : e '' cSet F A ((C∪A)ᶜ:Set V)=C := threeEquiv_c C A hd _ _ _
  have eA : e '' aSet F A ((C∪A)ᶜ:Set V)=A := threeEquiv_a C A hd _ _ _
  have eCC : e '' (cSet F A ((C∪A)ᶜ:Set V))ᶜ=Cᶜ := by rw [image_compl_equiv,eC]
  have hcut' : (f.transfer e).value (cross (cSet F A ((C∪A)ᶜ:Set V)) (cSet F A ((C∪A)ᶜ:Set V))ᶜ)=true := by
    change f.value _=true
    rw [cross_image,eC,eCC,hcut]
  have hdis' : (f.transfer e).value (clique (cSet F A ((C∪A)ᶜ:Set V))∪clique (cSet F A ((C∪A)ᶜ:Set V))ᶜ)=false := by
    change f.value _=false
    rw [Set.image_union,clique_image,clique_image,eC,eCC,hdis]
  have h := add_clique (f.transfer e) (hf.transfer e) hp hcard hk' hcut' hdis' i j l
  change f.value ((potentialEdgeEquiv e) '' _) = f.value ((potentialEdgeEquiv e) '' _) at h
  have hfix : potentialEdgeEquiv e '' fixedSet F A ((C∪A)ᶜ:Set V) i j l=fixedOn A (C∪A)ᶜ i j l := fixedOn_image C A hd _ _ _ i j l
  simp only [Set.image_union,hfix,clique_image,cross_image,eC,eA] at h
  exact h

def twoMap {V:Type} (C:Set V) : Vert C (Cᶜ:Set V) PEmpty →V
  | .inl x=>x.val
  | .inr (.inl x)=>x.val
  | .inr (.inr x)=>x.elim

theorem two_bijective {V:Type} (C:Set V) : Function.Bijective (twoMap C) := by
  constructor
  · intro x y h
    rcases x with x|⟨x|x⟩ <;> rcases y with y|⟨y|y⟩ <;> simp only [twoMap] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (y.prop (by rw [←h]; exact x.prop))
    · exact y.elim
    · exact False.elim (x.prop (by rw [h]; exact y.prop))
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
    · exact y.elim
    · exact x.elim
    · exact x.elim
    · exact x.elim
  · intro x
    by_cases hx:x∈C
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨x,hx⟩),rfl⟩

def twoEquiv {V C':Type} (C:Set V) (ec:C'≃C) : Vert C' (Cᶜ:Set V) PEmpty ≃ V :=
  (Equiv.sumCongr ec (Equiv.refl _)).trans (Equiv.ofBijective (twoMap C) (two_bijective C))

theorem twoEquiv_c {V C':Type} (C:Set V) (ec:C'≃C) :
    twoEquiv C ec '' cSet C' (Cᶜ:Set V) PEmpty=C := by
  rw [cSet,←Set.range_comp]
  change Set.range (fun x => (ec x).val)=C
  ext x
  constructor
  · rintro ⟨z,rfl⟩; exact (ec z).prop
  · intro hx
    obtain ⟨z,hz⟩ := ec.surjective ⟨x,hx⟩
    exact ⟨z,congrArg Subtype.val hz⟩

theorem automatic_on_one {V:Type} [Finite V] (f:GraphProperty V) {n c p t k:ℕ}
    (hf:DecidesWithin f k) (hn:Nat.card V=n) (hp:p.Prime) (ht:t≠0) (hc:c=p^t)
    (C:Set V) (hC:Nat.card C=c) (hA:(Cᶜ:Set V).Nonempty)
    (hk:k<W n c)
    (hcl:f.value (clique C)=false) (hd:f.dual.value (clique Cᶜ)=false) :
    f.value (cross C Cᶜ)=true := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p t
  have hcard : Nat.card F = p^t := GaloisField.card p t ht
  let : Finite F := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
  obtain ⟨ec⟩ : Nonempty (F≃C) := Finite.card_eq.mp (hcard.trans (hc.symm.trans hC.symm))
  let : Nonempty (Cᶜ:Set V) := hA.to_subtype
  let e := twoEquiv C ec
  have h_card := Nat.card_congr e
  rw [Nat.card_sum,Nat.card_sum,hn,hcard,←hc] at h_card
  have hempty : Nat.card PEmpty.{1}=0 := by simp
  rw [hempty,add_zero] at h_card
  have hsum : Nat.card (Cᶜ:Set V)=n-c := by omega
  have hk' : k<(Nat.card F).choose 2+Nat.card F*Nat.card (Cᶜ:Set V) := by
    rw [hcard,←hc,hsum]; exact hk
  have eC : e '' cSet F (Cᶜ:Set V) PEmpty=C := twoEquiv_c C _
  have eCC : e '' (cSet F (Cᶜ:Set V) PEmpty)ᶜ=Cᶜ := by rw [image_compl_equiv,eC]
  have hcl' : (f.transfer e).value (clique (cSet F (Cᶜ:Set V) PEmpty))=false := by
    change f.value _=false; rw [clique_image,eC,hcl]
  have hd' : (f.transfer e).dual.value (clique (cSet F (Cᶜ:Set V) PEmpty)ᶜ)=false := by
    rw [transfer_dual_value,clique_image,eCC,hd]
  have hh := automatic_cut_one F (Cᶜ:Set V) (f.transfer e) (hf.transfer e) hp hcard hk' hcl' hd'
  change f.value _=true at hh
  rw [cross_image,eC,eCC] at hh
  exact hh

theorem dual_dual_value {V:Type} (f:GraphProperty V) (S:Set (PotentialEdge V)) :
    f.dual.dual.value S=f.value S := by simp [GraphProperty.dual]

theorem automatic_on {V:Type} [Finite V] (f:GraphProperty V) {n c p t k:ℕ}
    (hf:DecidesWithin f k) (hn:Nat.card V=n) (hp:p.Prime) (ht:t≠0) (hc:c=p^t)
    (C:Set V) (hC:Nat.card C=c) (hA:(Cᶜ:Set V).Nonempty)
    (hk:k<W n c)
    (hcl:f.value (clique C)=false) (hclc:f.value (clique Cᶜ)=false)
    (hdl:f.dual.value (clique C)=false) (hdlc:f.dual.value (clique Cᶜ)=false) :
    f.value (cross C Cᶜ)=true ∧ f.value (clique C∪clique Cᶜ)=false := by
  refine ⟨automatic_on_one f hf hn hp ht hc C hC hA hk hcl hdlc,?_⟩
  have h := automatic_on_one f.dual (hf.dual) hn hp ht hc C hC hA hk hdl
    (by rw [dual_dual_value]; exact hclc)
  change Bool.not (f.value (cross C Cᶜ)ᶜ)=true at h
  rw [clique_compl] at h
  simpa using h

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.partition_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.partition_bijective
/-- info: 'TopComb.Evasive.FourFifths.Three.threeEquiv_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.threeEquiv_c
/-- info: 'TopComb.Evasive.FourFifths.Three.threeEquiv_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.threeEquiv_a
/-- info: 'TopComb.Evasive.FourFifths.Three.threeEquiv_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.threeEquiv_b
/-- info: 'TopComb.Evasive.FourFifths.Three.partition_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.partition_card
/-- info: 'TopComb.Evasive.FourFifths.Three.transfer_dual_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.transfer_dual_value
/-- info: 'TopComb.Evasive.FourFifths.Three.add_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.add_on
/-- info: 'TopComb.Evasive.FourFifths.Three.two_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.two_bijective
/-- info: 'TopComb.Evasive.FourFifths.Three.automatic_on_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.automatic_on_one
/-- info: 'TopComb.Evasive.FourFifths.Three.automatic_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.automatic_on
