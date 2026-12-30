module

public import TopComb.ExteriorRank.IsolatedLinks

@[expose] public section

/-!
# Parity of partition expansions

Combinatorial identities modulo `2` for sums over partitions of a finite set into two faces
with one omitted vertex each.

* `high_partition_parity`: the expansion over partitions of `insert b U` anchored at `b`
  (`HighIndex`) reduces modulo `2` to the sum over ordered pairs of disjoint `r`-faces of `U`
  (`PairOn U r`), where `|U| = 2r + 1`; the other terms cancel by the involution `highSwap`.
* `low_partition_parity`: the symmetrized expansion over partitions of `U` without the anchor
  `a` (`LowIndex`) has the same surviving terms.
* `partition_parity_transfer`: the two expansions agree.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open Finset
open scoped BigOperators
open Matrix
open Finset Matrix TopComb.DisjointRank

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
section Parity
variable {α F : Type*} [Fintype α] [DecidableEq α] [Field F] [CharP F 2]

lemma charTwo_add_self (x : F) : x+x=0 := by
  rw [← two_mul,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_mul]

/-- Ordered disjoint face pairs with one unallocated vertex. -/
abbrev PairOn (U : Finset α) (r : ℕ) :=
  {q : Finset α × Finset α // q.1⊆U ∧ q.2⊆U ∧ q.1.card=r ∧ q.2.card=r ∧ Disjoint q.1 q.2}

noncomputable instance pairOnFintype (U : Finset α) (r : ℕ) : Fintype (PairOn U r) :=
  Fintype.ofFinite _

/-- The unique vertex of `U` (with `|U| = 2r + 1`) in neither face of the pair `q`. -/
def missingVertex {U : Finset α} {r : ℕ} (hU : U.card=2*r+1) (q : PairOn U r) : α :=
  Classical.choose (Finset.card_eq_one.mp (by
    have hsub : q.val.1∪q.val.2 ⊆ U := Finset.union_subset q.property.1 q.property.2.1
    have hc := Finset.card_sdiff_of_subset hsub
    rw [Finset.card_union_of_disjoint q.property.2.2.2.2,q.property.2.2.1,q.property.2.2.2.1,
      hU] at hc
    omega : (U \ (q.val.1∪q.val.2)).card=1))

omit [Fintype α] in
lemma missingVertex_spec {U : Finset α} {r : ℕ} (hU : U.card=2*r+1) (q : PairOn U r) :
    U \ (q.val.1∪q.val.2) = {missingVertex hU q} := by
  have hsub : q.val.1∪q.val.2 ⊆ U := Finset.union_subset q.property.1 q.property.2.1
  have hc := Finset.card_sdiff_of_subset hsub
  rw [Finset.card_union_of_disjoint q.property.2.2.2.2,q.property.2.2.1,q.property.2.2.2.1,hU] at hc
  have he : (U \ (q.val.1∪q.val.2)).card=1 := by omega
  exact Classical.choose_spec (Finset.card_eq_one.mp he)

omit [Fintype α] in
lemma missingVertex_mem {U : Finset α} {r : ℕ} (hU : U.card=2*r+1) (q : PairOn U r) :
    missingVertex hU q∈U ∧ missingVertex hU q∉q.val.1 ∧ missingVertex hU q∉q.val.2 := by
  have h : missingVertex hU q∈U \ (q.val.1∪q.val.2) := by rw [missingVertex_spec hU q]; simp
  simpa [Finset.mem_sdiff,Finset.mem_union,not_or] using h

/-- One summand of the high C2 expansion: partition J, anchored by b in A,
and omit one vertex from each half. -/
abbrev HighIndex (J : Finset α) (r : ℕ) (b : α) :=
  {z : Finset α × α × α //
    z.1⊆J ∧ z.1.card=r+1 ∧ b∈z.1 ∧ z.2.1∈z.1 ∧ z.2.2∈J\z.1}

noncomputable instance highIndexFintype (J : Finset α) (r : ℕ) (b : α) : Fintype (HighIndex J r b)
    :=
  Fintype.ofFinite _

/-- The left face `A \ {x}` of a high index `(A, x, y)`. -/
def highLeft {J : Finset α} {r : ℕ} {b : α} (z : HighIndex J r b) : Finset α :=
  z.val.1.erase z.val.2.1

/-- The right face `(J \ A) \ {y}` of a high index `(A, x, y)`. -/
def highRight {J : Finset α} {r : ℕ} {b : α} (z : HighIndex J r b) : Finset α :=
  (J\z.val.1).erase z.val.2.2

/-- High indices whose omitted left vertex is not the anchor `b`. -/
abbrev HighBad (J : Finset α) (r : ℕ) (b : α) :=
  {z : HighIndex J r b // z.val.2.1≠b}

/-- High indices whose omitted left vertex is the anchor `b`. -/
abbrev HighGood (J : Finset α) (r : ℕ) (b : α) :=
  {z : HighIndex J r b // z.val.2.1=b}

/-- The involution on `HighBad` that exchanges the two omitted vertices. -/
def highSwap {J : Finset α} {r : ℕ} {b : α} (z : HighBad J r b) : HighBad J r b := by
  rcases z with ⟨⟨⟨A,x,y⟩,hsub,hA,hb,hx,hy⟩,hxb⟩
  have hyA := (Finset.mem_sdiff.mp hy).2
  have hxJ := hsub hx
  have hyJ := (Finset.mem_sdiff.mp hy).1
  have hxy : x≠y := fun he => hyA (he ▸ hx)
  refine ⟨⟨(insert y (A.erase x),y,x),?_,?_,?_,?_,?_⟩,?_⟩
  · exact Finset.insert_subset hyJ ((Finset.erase_subset _ _).trans hsub)
  · rw [Finset.card_insert_of_notMem (fun he=>hyA (Finset.mem_of_mem_erase he)),
      Finset.card_erase_of_mem hx,hA]; omega
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxb,hb⟩)
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_sdiff.mpr ⟨hxJ,by simp [hxy]⟩
  · change y≠b
    intro he
    exact hyA (he.symm ▸ hb)

omit [Fintype α] in
lemma highSwap_left {J : Finset α} {r : ℕ} {b : α} (z : HighBad J r b) :
    highLeft (highSwap z).val = highLeft z.val := by
  rcases z with ⟨⟨⟨A,x,y⟩,hsub,hA,hb,hx,hy⟩,hxb⟩
  exact Finset.erase_insert (fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_of_mem_erase h))

omit [Fintype α] in
lemma highSwap_right {J : Finset α} {r : ℕ} {b : α} (z : HighBad J r b) :
    highRight (highSwap z).val = highRight z.val := by
  rcases z with ⟨⟨⟨A,x,y⟩,hsub,hA,hb,hx,hy⟩,hxb⟩
  change (J\insert y (A.erase x)).erase x = (J\A).erase y
  ext a
  simp only [Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,not_or,not_and]
  by_cases hxa : a=x
  · subst a
    simp [hx]
  · simp [hxa]
    tauto

omit [Fintype α] in
lemma highSwap_involutive {J : Finset α} {r : ℕ} {b : α} :
    Function.Involutive (highSwap (J:=J) (r:=r) (b:=b)) := by
  intro z
  rcases z with ⟨⟨⟨A,x,y⟩,hsub,hA,hb,hx,hy⟩,hxb⟩
  apply Subtype.ext
  apply Subtype.ext
  change (insert x ((insert y (A.erase x)).erase y),x,y)=(A,x,y)
  rw [Finset.erase_insert (fun he=>(Finset.mem_sdiff.mp hy).2 (Finset.mem_of_mem_erase he)),
    Finset.insert_erase hx]

omit [Fintype α] in
lemma highSwap_ne {J : Finset α} {r : ℕ} {b : α} (z : HighBad J r b) :
    highSwap z≠z := by
  intro he
  rcases z with ⟨⟨⟨A,x,y⟩,hsub,hA,hb,hx,hy⟩,hxb⟩
  have hh : y=x := congrArg (fun p : HighBad J r b=>p.val.val.2.1) he
  exact (Finset.mem_sdiff.mp hy).2 (hh.symm ▸ hx)

lemma highBad_cancel {J : Finset α} {r : ℕ} {b : α} (W : Finset α → Finset α → F) :
    (∑ z : HighBad J r b,W (highLeft z.val) (highRight z.val))=0 := by
  classical
  apply Finset.sum_involution (g:=fun z _ => highSwap z)
  · intro z _
    rw [highSwap_left,highSwap_right,charTwo_add_self]
  · intro z _ _
    exact highSwap_ne z
  · intro z _
    exact Finset.mem_univ _
  · intro z _
    exact highSwap_involutive z

/-- The face pair of a good high index. -/
def highGoodToPair (U : Finset α) (b : α) (r : ℕ)
    (hU : U.card=2*r+1) (hb : b∉U) (z : HighGood (insert b U) r b) : PairOn U r := by
  rcases z with ⟨⟨⟨A,x,y⟩,hsub,hA,hbA,hx,hy⟩,hxb⟩
  change x=b at hxb
  subst x
  have hJ : (insert b U).card=2*(r+1) := by rw [Finset.card_insert_of_notMem hb,hU]; omega
  refine ⟨(A.erase b,((insert b U)\A).erase y),?_,?_,?_,?_,?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase ha)) with he|he
    · exact False.elim ((Finset.mem_erase.mp ha).1 he)
    · exact he
  · intro a ha
    have hm := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha)
    rcases Finset.mem_insert.mp hm.1 with he|he
    · exact False.elim (hm.2 (he.symm ▸ hbA))
    · exact he
  · rw [Finset.card_erase_of_mem hbA,hA]; omega
  · rw [Finset.card_erase_of_mem hy,Finset.card_sdiff_of_subset hsub,hJ,hA]; omega
  · exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) Finset.disjoint_sdiff)

/-- The good high index of a face pair; inverse to `highGoodToPair`. -/
def highGoodFromPair (U : Finset α) (b : α) (r : ℕ)
    (hU : U.card=2*r+1) (hb : b∉U) (q : PairOn U r) : HighGood (insert b U) r b := by
  let y := missingVertex hU q
  obtain ⟨hyU,hyR,hyC⟩ := missingVertex_mem hU q
  have hyb : y≠b := fun he => hb (he ▸ hyU)
  have hbR : b∉q.val.1 := fun he=>hb (q.property.1 he)
  refine ⟨⟨(insert b q.val.1,b,y),?_,?_,?_,?_,?_⟩,rfl⟩
  · exact Finset.insert_subset_insert _ q.property.1
  · rw [Finset.card_insert_of_notMem hbR,q.property.2.2.1]
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hyU,by
      change y∉insert b q.val.1
      exact fun he => (Finset.mem_insert.mp he).elim hyb hyR⟩

/-- With omission x=b, the surviving high summands correspond bijectively to
ordered disjoint r-faces on U. -/
def highGoodEquiv (U : Finset α) (b : α) (r : ℕ)
    (hU : U.card=2*r+1) (hb : b∉U) :
    HighGood (insert b U) r b ≃ PairOn U r where
  toFun := highGoodToPair U b r hU hb
  invFun := highGoodFromPair U b r hU hb
  left_inv := by
    rintro ⟨⟨⟨A,x,y⟩,hsub,hA,hbA,hx,hy⟩,hxb⟩
    change x=b at hxb
    subst x
    apply Subtype.ext
    apply Subtype.ext
    change (insert b (A.erase b),b,missingVertex hU _)=(A,b,y)
    rw [Finset.insert_erase hbA]
    congr 2
    have he : U \ (A.erase b ∪ (((insert b U)\A).erase y)) = {y} := by
      ext z
      have hyA := (Finset.mem_sdiff.mp hy).2
      have hyU : y∈U := by
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hy).1 with h|h
        · exact False.elim (hyA (h.symm ▸ hbA))
        · exact h
      simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_erase,Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hzB : z≠b := fun h' => hb (h' ▸ h.1)
        by_contra hn
        by_cases hzA : z∈A
        · exact h.2 (Or.inl ⟨hzB,hzA⟩)
        · exact h.2 (Or.inr ⟨hn,Or.inr h.1,hzA⟩)
      · rintro rfl
        exact ⟨hyU,by simp [hyA]⟩
    have he' := missingVertex_spec hU (show PairOn U r from
      highGoodToPair U b r hU hb ⟨⟨(A,b,y),hsub,hA,hbA,hx,hy⟩,rfl⟩)
    change U \ (A.erase b ∪ (((insert b U)\A).erase y)) = _ at he'
    exact Finset.singleton_injective (he'.symm.trans he)
  right_inv := by
    intro q
    apply Subtype.ext
    have hbR : b∉q.val.1 := fun he=>hb (q.property.1 he)
    change ((insert b q.val.1).erase b,
      ((insert b U)\insert b q.val.1).erase (missingVertex hU q)) = q.val
    rw [Finset.erase_insert hbR]
    congr 1
    ext z
    have hsubR := q.property.1
    have hsubC := q.property.2.1
    have hdis := q.property.2.2.2.2
    obtain ⟨hyU,hyR,hyC⟩ := missingVertex_mem hU q
    have he := missingVertex_spec hU q
    have hzmiss : z∈U ∧ z∉q.val.1 ∧ z∉q.val.2 ↔ z=missingVertex hU q := by
      have hh : z∈U\(q.val.1∪q.val.2) ↔ z∈({missingVertex hU q}:Finset α) := by rw [he]
      simpa [Finset.mem_sdiff,Finset.mem_union,not_or] using hh
    simp only [Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,not_or]
    constructor
    · rintro ⟨hy,hu,hbn,hR⟩
      have hzU : z∈U := hu.resolve_left hbn
      by_contra hC
      exact hy (hzmiss.mp ⟨hzU,hR,hC⟩)
    · intro hC
      exact ⟨fun he=>hyC (he ▸ hC),Or.inr (hsubC hC),fun he=>hb (he ▸ hsubC hC),
        fun hR=>Finset.disjoint_left.mp hdis hR hC⟩

/-- The high anchored unordered-partition expansion reduces modulo 2 to all
ordered disjoint r-face pairs of the odd-sized set U. -/
theorem high_partition_parity (U : Finset α) (b : α) (r : ℕ)
    (hU : U.card=2*r+1) (hb : b∉U) (W : Finset α → Finset α → F) :
    (∑ z : HighIndex (insert b U) r b,W (highLeft z) (highRight z)) =
      ∑ q : PairOn U r,W q.val.1 q.val.2 := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun z : HighIndex (insert b U) r b => z.val.2.1=b)
    (fun z => W (highLeft z) (highRight z))
  change (∑ z : HighGood (insert b U) r b,W (highLeft z.val) (highRight z.val)) +
    (∑ z : HighBad (insert b U) r b,W (highLeft z.val) (highRight z.val)) = _ at h
  rw [← h,highBad_cancel,add_zero]
  apply Fintype.sum_equiv (highGoodEquiv U b r hU hb)
  rintro ⟨⟨⟨A,x,y⟩,hsub,hA,hbA,hx,hy⟩,hxb⟩
  change x=b at hxb
  subst x
  rfl

/-- Ordered partition of U without anchor a, with one omission from each
of the two faces obtained by adding a. -/
abbrev LowIndex (U : Finset α) (r : ℕ) (a : α) :=
  {z : Finset α × α × α // z.1⊆U.erase a ∧ z.1.card=r ∧
    z.2.1∈insert a z.1 ∧ z.2.2∈insert a ((U.erase a)\z.1)}

noncomputable instance lowIndexFintype (U : Finset α) (r : ℕ) (a : α) : Fintype (LowIndex U r a) :=
  Fintype.ofFinite _

/-- The left face `(insert a P) \ {x}` of a low index `(P, x, y)`. -/
def lowLeft {U : Finset α} {r : ℕ} {a : α} (z : LowIndex U r a) : Finset α :=
  (insert a z.val.1).erase z.val.2.1

/-- The right face `(insert a ((U \ {a}) \ P)) \ {y}` of a low index `(P, x, y)`. -/
def lowRight {U : Finset α} {r : ℕ} {a : α} (z : LowIndex U r a) : Finset α :=
  (insert a ((U.erase a)\z.val.1)).erase z.val.2.2

/-- Low indices in which neither omitted vertex is the anchor `a`. -/
abbrev LowBad (U : Finset α) (r : ℕ) (a : α) :=
  {z : LowIndex U r a // ¬ (z.val.2.1=a ∨ z.val.2.2=a)}
/-- Low indices in which one omitted vertex is the anchor `a`. -/
abbrev LowGood (U : Finset α) (r : ℕ) (a : α) :=
  {z : LowIndex U r a // z.val.2.1=a ∨ z.val.2.2=a}

/-- The involution on `LowBad` that exchanges the two omitted vertices. -/
def lowSwap {U : Finset α} {r : ℕ} {a : α} (z : LowBad U r a) : LowBad U r a := by
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hx,hy⟩,hz⟩
  change ¬ (x=a∨y=a) at hz
  have hxa : x≠a := fun he=>hz (Or.inl he)
  have hya : y≠a := fun he=>hz (Or.inr he)
  have hxP : x∈P := (Finset.mem_insert.mp hx).resolve_left hxa
  have hyQ : y∈(U.erase a)\P := (Finset.mem_insert.mp hy).resolve_left hya
  have hyP := (Finset.mem_sdiff.mp hyQ).2
  have hxy : x≠y := fun he=>hyP (he ▸ hxP)
  refine ⟨⟨(insert y (P.erase x),y,x),?_,?_,?_,?_⟩,?_⟩
  · exact Finset.insert_subset (Finset.mem_sdiff.mp hyQ).1 ((Finset.erase_subset _ _).trans hP)
  · have hpos : 0<P.card := Finset.card_pos.mpr ⟨x,hxP⟩
    change P.card=r at hc
    rw [Finset.card_insert_of_notMem (fun he=>hyP (Finset.mem_of_mem_erase he)),
      Finset.card_erase_of_mem hxP,hc]
    omega
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_sdiff.mpr ⟨hP hxP,by simp [hxy]⟩
  · exact fun he=>he.elim hya hxa

omit [Fintype α] in
lemma lowSwap_left {U : Finset α} {r : ℕ} {a : α} (z : LowBad U r a) :
    lowLeft (lowSwap z).val=lowLeft z.val := by
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hx,hy⟩,hz⟩
  change ¬ (x=a∨y=a) at hz
  have hxa : x≠a := fun he=>hz (Or.inl he)
  have hya : y≠a := fun he=>hz (Or.inr he)
  have hyP := (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hy).resolve_left hya)).2
  change (insert a (insert y (P.erase x))).erase y = (insert a P).erase x
  ext t
  simp only [Finset.mem_erase,Finset.mem_insert]
  by_cases hty : t=y
  · subst t
    simp [hya,hyP]
  · by_cases hta : t=a
    · subst t
      simp [Ne.symm hxa,hty]
    · simp [hta,hty]

omit [Fintype α] in
lemma lowSwap_right {U : Finset α} {r : ℕ} {a : α} (z : LowBad U r a) :
    lowRight (lowSwap z).val=lowRight z.val := by
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hx,hy⟩,hz⟩
  change ¬ (x=a∨y=a) at hz
  have hxa : x≠a := fun he=>hz (Or.inl he)
  have hya : y≠a := fun he=>hz (Or.inr he)
  have hxP : x∈P := (Finset.mem_insert.mp hx).resolve_left hxa
  have hyQ : y∈(U.erase a)\P := (Finset.mem_insert.mp hy).resolve_left hya
  have hyJ := (Finset.mem_sdiff.mp hyQ).1
  have hyP := (Finset.mem_sdiff.mp hyQ).2
  change (insert a ((U.erase a)\insert y (P.erase x))).erase x =
    (insert a ((U.erase a)\P)).erase y
  ext t
  simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_sdiff,not_or,not_and]
  by_cases htx : t=x
  · subst t
    simp [hxa,hxP]
  · by_cases hty : t=y
    · subst t
      simp [hya]
    · tauto

omit [Fintype α] in
lemma lowSwap_involutive {U : Finset α} {r : ℕ} {a : α} :
    Function.Involutive (lowSwap (U:=U) (r:=r) (a:=a)) := by
  intro z
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hx,hy⟩,hz⟩
  change ¬ (x=a∨y=a) at hz
  have hxa : x≠a := fun he=>hz (Or.inl he)
  have hya : y≠a := fun he=>hz (Or.inr he)
  have hxP : x∈P := (Finset.mem_insert.mp hx).resolve_left hxa
  have hyP := (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hy).resolve_left hya)).2
  apply Subtype.ext
  apply Subtype.ext
  change (insert x ((insert y (P.erase x)).erase y),x,y)=(P,x,y)
  rw [Finset.erase_insert (fun he=>hyP (Finset.mem_of_mem_erase he)),Finset.insert_erase hxP]

omit [Fintype α] in
lemma lowSwap_ne {U : Finset α} {r : ℕ} {a : α} (z : LowBad U r a) : lowSwap z≠z := by
  intro he
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hx,hy⟩,hz⟩
  change ¬ (x=a∨y=a) at hz
  have hxa : x≠a := fun he=>hz (Or.inl he)
  have hya : y≠a := fun he=>hz (Or.inr he)
  have hxP : x∈P := (Finset.mem_insert.mp hx).resolve_left hxa
  have hyP := (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hy).resolve_left hya)).2
  have hh : y=x := congrArg (fun p : LowBad U r a=>p.val.val.2.1) he
  exact hyP (hh.symm ▸ hxP)

lemma lowBad_cancel {U : Finset α} {r : ℕ} {a : α} (W : Finset α → Finset α → F) :
    (∑ z : LowBad U r a,W (lowLeft z.val) (lowRight z.val))=0 := by
  classical
  apply Finset.sum_involution (g:=fun z _ => lowSwap z)
  · intro z _
    rw [lowSwap_left,lowSwap_right,charTwo_add_self]
  · intro z _ _
    exact lowSwap_ne z
  · intro z _
    exact Finset.mem_univ _
  · intro z _
    exact lowSwap_involutive z

/-- The face pair of a good low index. -/
def lowGoodToPair (U : Finset α) (a : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) (z : LowGood U r a) : PairOn U r := by
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hx,hy⟩,hz⟩
  change x=a∨y=a at hz
  let Q := (U.erase a)\P
  have hPa : a∉P := fun h=>Finset.notMem_erase _ _ (hP h)
  have hQa : a∉Q := fun h=>Finset.notMem_erase _ _ (Finset.mem_sdiff.mp h).1
  have hQ : Q.card=r := by
    unfold Q
    rw [Finset.card_sdiff_of_subset hP,Finset.card_erase_of_mem ha,hU,hc]
    omega
  have hPU : P⊆U := hP.trans (Finset.erase_subset _ _)
  have hQU : Q⊆U := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  refine ⟨((insert a P).erase x,(insert a Q).erase y),?_,?_,?_,?_,?_⟩
  · exact (Finset.erase_subset _ _).trans (Finset.insert_subset ha hPU)
  · exact (Finset.erase_subset _ _).trans (Finset.insert_subset ha hQU)
  · rw [Finset.card_erase_of_mem hx,Finset.card_insert_of_notMem hPa,hc]; omega
  · rw [Finset.card_erase_of_mem hy,Finset.card_insert_of_notMem hQa,hQ]; omega
  · apply Finset.disjoint_left.mpr
    intro t ht1 ht2
    obtain ⟨htx,ht1⟩ := Finset.mem_erase.mp ht1
    obtain ⟨hty,ht2⟩ := Finset.mem_erase.mp ht2
    have hta : t≠a := by
      intro he
      exact hz.elim (fun h=>htx (he.trans h.symm)) (fun h=>hty (he.trans h.symm))
    exact (Finset.mem_sdiff.mp ((Finset.mem_insert.mp ht2).resolve_left hta)).2
      ((Finset.mem_insert.mp ht1).resolve_left hta)

omit [Fintype α] in
lemma lowGood_left_val (U : Finset α) (a : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) (z : LowGood U r a) :
    (lowGoodToPair U a r hU ha z).val.1 = lowLeft z.val := by
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hx,hy⟩,hz⟩
  rfl

omit [Fintype α] in
lemma lowGood_right_val (U : Finset α) (a : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) (z : LowGood U r a) :
    (lowGoodToPair U a r hU ha z).val.2 = lowRight z.val := by
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hx,hy⟩,hz⟩
  rfl

omit [Fintype α] in
/-- The omitted non-anchor vertex (if one exists) is the unique vertex
outside the two remaining disjoint faces. -/
lemma lowGood_missing_left (U : Finset α) (a : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) (z : LowGood U r a)
    (hx : z.val.val.2.1≠a) :
    z.val.val.2.1=missingVertex hU (lowGoodToPair U a r hU ha z) := by
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hxP,hyQ⟩,hz⟩
  change x≠a at hx
  have hx' : x∈P := (Finset.mem_insert.mp hxP).resolve_left hx
  have hxU : x∈U := Finset.mem_of_mem_erase (hP hx')
  have hmem : x∈U \ ((lowGoodToPair U a r hU ha ⟨⟨(P,x,y),hP,hc,hxP,hyQ⟩,hz⟩).val.1 ∪
      (lowGoodToPair U a r hU ha ⟨⟨(P,x,y),hP,hc,hxP,hyQ⟩,hz⟩).val.2) := by
    change x∈ U \ ((insert a P).erase x ∪ (insert a ((U.erase a)\P)).erase y)
    refine Finset.mem_sdiff.mpr ⟨hxU,?_⟩
    simp [Finset.mem_union,hx,hx']
  rw [missingVertex_spec hU] at hmem
  exact Finset.mem_singleton.mp hmem

omit [Fintype α] in
lemma lowGood_missing_right (U : Finset α) (a : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) (z : LowGood U r a)
    (hy : z.val.val.2.2≠a) :
    z.val.val.2.2=missingVertex hU (lowGoodToPair U a r hU ha z) := by
  rcases z with ⟨⟨⟨P,x,y⟩,hP,hc,hxP,hyQ⟩,hz⟩
  change y≠a at hy
  have hy' : y∈(U.erase a)\P := (Finset.mem_insert.mp hyQ).resolve_left hy
  have hyP := (Finset.mem_sdiff.mp hy').2
  have hyU : y∈U := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy').1
  have hmem : y∈U \ ((lowGoodToPair U a r hU ha ⟨⟨(P,x,y),hP,hc,hxP,hyQ⟩,hz⟩).val.1 ∪
      (lowGoodToPair U a r hU ha ⟨⟨(P,x,y),hP,hc,hxP,hyQ⟩,hz⟩).val.2) := by
    change y∈ U \ ((insert a P).erase x ∪ (insert a ((U.erase a)\P)).erase y)
    refine Finset.mem_sdiff.mpr ⟨hyU,?_⟩
    simp [Finset.mem_union,hy,hyP]
  rw [missingVertex_spec hU] at hmem
  exact Finset.mem_singleton.mp hmem

omit [Fintype α] in
lemma lowGoodToPair_injective (U : Finset α) (a : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) :
    Function.Injective (lowGoodToPair U a r hU ha) := by
  intro z w he
  have hL := congrArg (fun q : PairOn U r=>q.val.1) he
  have hR := congrArg (fun q : PairOn U r=>q.val.2) he
  have hx : z.val.val.2.1=w.val.val.2.1 := by
    by_cases hz : z.val.val.2.1=a
    · have hz' : a∉(lowGoodToPair U a r hU ha z).val.1 := by
        rw [lowGood_left_val,lowLeft,hz]
        exact Finset.notMem_erase _ _
      have hw : w.val.val.2.1=a := by
        by_contra hn
        exact hz' (hL ▸ (Finset.mem_erase.mpr ⟨Ne.symm hn,Finset.mem_insert_self _ _⟩))
      rw [hz,hw]
    · have hz' : a∈(lowGoodToPair U a r hU ha z).val.1 := by
        rw [lowGood_left_val,lowLeft]
        exact Finset.mem_erase.mpr ⟨Ne.symm hz,Finset.mem_insert_self _ _⟩
      have hw : w.val.val.2.1≠a := by
        intro hw'
        have hmem := hL ▸ hz'
        rw [lowGood_left_val,lowLeft,hw'] at hmem
        exact Finset.notMem_erase _ _ hmem
      rw [lowGood_missing_left U a r hU ha z hz,
        lowGood_missing_left U a r hU ha w hw,he]
  have hy : z.val.val.2.2=w.val.val.2.2 := by
    by_cases hz : z.val.val.2.2=a
    · have hz' : a∉(lowGoodToPair U a r hU ha z).val.2 := by
        rw [lowGood_right_val,lowRight,hz]
        exact Finset.notMem_erase _ _
      have hw : w.val.val.2.2=a := by
        by_contra hn
        have hmem : a∈(lowGoodToPair U a r hU ha w).val.2 := by
          rw [lowGood_right_val,lowRight]
          exact Finset.mem_erase.mpr ⟨Ne.symm hn,Finset.mem_insert_self _ _⟩
        exact hz' (hR.symm ▸ hmem)
      rw [hz,hw]
    · have hz' : a∈(lowGoodToPair U a r hU ha z).val.2 := by
        rw [lowGood_right_val,lowRight]
        exact Finset.mem_erase.mpr ⟨Ne.symm hz,Finset.mem_insert_self _ _⟩
      have hw : w.val.val.2.2≠a := by
        intro hw'
        have hmem := hR ▸ hz'
        rw [lowGood_right_val,lowRight,hw'] at hmem
        exact Finset.notMem_erase _ _ hmem
      rw [lowGood_missing_right U a r hU ha z hz,
        lowGood_missing_right U a r hU ha w hw,he]
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rw [lowGood_left_val,lowGood_left_val,lowLeft,lowLeft,hx] at hL
    have h := congrArg (insert w.val.val.2.1) hL
    rw [Finset.insert_erase (hx ▸ z.val.property.2.2.1),Finset.insert_erase w.val.property.2.2.1]
        at h
    have h' := congrArg (fun s : Finset α=>s.erase a) h
    rw [Finset.erase_insert (fun he=>Finset.notMem_erase _ _ (z.val.property.1 he)),
      Finset.erase_insert (fun he=>Finset.notMem_erase _ _ (w.val.property.1 he))] at h'
    exact h'
  · exact Prod.ext hx hy

omit [Fintype α] in
lemma missingVertex_cover {U : Finset α} {r : ℕ} (hU : U.card=2*r+1) (q : PairOn U r) (t : α) :
    t∈U ↔ t∈q.val.1 ∨ t∈q.val.2 ∨ t=missingVertex hU q := by
  constructor
  · intro ht
    by_cases hR : t∈q.val.1
    · exact Or.inl hR
    · by_cases hC : t∈q.val.2
      · exact Or.inr (Or.inl hC)
      · have hm : t∈U \ (q.val.1∪q.val.2) :=
          Finset.mem_sdiff.mpr ⟨ht,by simp [hR,hC]⟩
        rw [missingVertex_spec hU q] at hm
        exact Or.inr (Or.inr (Finset.mem_singleton.mp hm))
  · rintro (h|h|rfl)
    · exact q.property.1 h
    · exact q.property.2.1 h
    · exact (missingVertex_mem hU q).1

omit [Fintype α] in
lemma lowGoodToPair_surjective (U : Finset α) (a : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) :
    Function.Surjective (lowGoodToPair U a r hU ha) := by
  intro q
  let R := q.val.1
  let C := q.val.2
  let y := missingVertex hU q
  obtain ⟨hR,hC,hr,hc,hd⟩ := q.property
  obtain ⟨hyU,hyR,hyC⟩ := missingVertex_mem hU q
  change y∈U at hyU
  change y∉R at hyR
  change y∉C at hyC
  have hcov (t : α) : t∈U ↔ t∈R ∨ t∈C ∨ t=y := missingVertex_cover hU q t
  by_cases haR : a∈R
  · let P := insert y (R.erase a)
    have hya : y≠a := fun he=>hyR (he.symm ▸ haR)
    have hPa : P⊆U.erase a := by
      intro t ht
      rcases Finset.mem_insert.mp ht with he|he
      · subst t; exact Finset.mem_erase.mpr ⟨hya,hyU⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1,hR (Finset.mem_of_mem_erase he)⟩
    have hp : P.card=r := by
      have hpos : 0<R.card := Finset.card_pos.mpr ⟨a,haR⟩
      change R.card=r at hr
      unfold P
      rw [Finset.card_insert_of_notMem (fun he=>hyR (Finset.mem_of_mem_erase he)),
        Finset.card_erase_of_mem haR,hr]
      omega
    have hQ : (U.erase a)\P=C := by
      ext t
      have haC : a∉C := fun h=>Finset.disjoint_left.mp hd haR h
      simp only [P,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,not_or,not_and]
      constructor
      · intro h
        rcases (hcov t).mp h.1.2 with hR'|hC'|he
        · exact False.elim (h.2.2 h.1.1 hR')
        · exact hC'
        · exact False.elim (h.2.1 he)
      · intro ht
        exact ⟨⟨fun he=>haC (he ▸ ht),hC ht⟩,fun he=>hyC (he ▸ ht),
          fun _ hR'=>Finset.disjoint_left.mp hd hR' ht⟩
    let z : LowGood U r a :=
      ⟨⟨(P,y,a),hPa,hp,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        Finset.mem_insert_self _ _⟩,Or.inr rfl⟩
    refine ⟨z,?_⟩
    apply Subtype.ext
    change ((insert a P).erase y,(insert a ((U.erase a)\P)).erase a)=(R,C)
    rw [hQ,Finset.erase_insert (fun h=>Finset.disjoint_left.mp hd haR h)]
    congr 1
    ext t
    simp only [P,Finset.mem_erase,Finset.mem_insert]
    constructor
    · rintro ⟨hn,h|h|h⟩
      · exact h.symm ▸ haR
      · exact False.elim (hn h)
      · exact h.2
    · intro ht
      refine ⟨fun he=>hyR (he ▸ ht),?_⟩
      by_cases he : t=a
      · exact Or.inl he
      · exact Or.inr (Or.inr ⟨he,ht⟩)
  · by_cases haC : a∈C
    · have hya : y≠a := fun he=>hyC (he.symm ▸ haC)
      have hPa : R⊆U.erase a := fun t ht=>Finset.mem_erase.mpr ⟨fun he=>haR (he ▸ ht),hR ht⟩
      have hyQ : y∈(U.erase a)\R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hya,hyU⟩,hyR⟩
      have hQ : (U.erase a)\R=insert y (C.erase a) := by
        ext t
        simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
        constructor
        · intro h
          rcases (hcov t).mp h.1.2 with hR'|hC'|he
          · exact False.elim (h.2 hR')
          · exact Or.inr ⟨h.1.1,hC'⟩
          · exact Or.inl he
        · rintro (rfl|h)
          · exact ⟨⟨hya,hyU⟩,hyR⟩
          · exact ⟨⟨h.1,hC h.2⟩,fun hR'=>Finset.disjoint_left.mp hd hR' h.2⟩
      let z : LowGood U r a :=
        ⟨⟨(R,a,y),hPa,hr,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hyQ⟩,Or.inl rfl⟩
      refine ⟨z,?_⟩
      apply Subtype.ext
      change ((insert a R).erase a,(insert a ((U.erase a)\R)).erase y)=(R,C)
      rw [Finset.erase_insert haR,hQ]
      congr 1
      ext t
      simp only [Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨hn,h|h|h⟩
        · exact h.symm ▸ haC
        · exact False.elim (hn h)
        · exact h.2
      · intro ht
        refine ⟨fun he=>hyC (he ▸ ht),?_⟩
        by_cases he : t=a
        · exact Or.inl he
        · exact Or.inr (Or.inr ⟨he,ht⟩)
    · have hPa : R⊆U.erase a := fun t ht=>Finset.mem_erase.mpr ⟨fun he=>haR (he ▸ ht),hR ht⟩
      have hay : a=y := ((hcov a).mp ha).resolve_left haR |>.resolve_left haC
      have hQ : (U.erase a)\R=C := by
        ext t
        simp only [Finset.mem_sdiff,Finset.mem_erase]
        constructor
        · intro h
          rcases (hcov t).mp h.1.2 with hR'|hC'|he
          · exact False.elim (h.2 hR')
          · exact hC'
          · exact False.elim (h.1.1 (he.trans hay.symm))
        · intro ht
          exact ⟨⟨fun he=>haC (he ▸ ht),hC ht⟩,fun hR'=>Finset.disjoint_left.mp hd hR' ht⟩
      let z : LowGood U r a :=
        ⟨⟨(R,a,a),hPa,hr,Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩,Or.inl rfl⟩
      refine ⟨z,?_⟩
      apply Subtype.ext
      change ((insert a R).erase a,(insert a ((U.erase a)\R)).erase a)=(R,C)
      rw [Finset.erase_insert haR,hQ,Finset.erase_insert haC]

/-- The lower ordered partition expansion after symmetrization has the very
same surviving disjoint-face terms as the high anchored expansion. -/
theorem low_partition_parity (U : Finset α) (a : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) (W : Finset α → Finset α → F) :
    (∑ z : LowIndex U r a,W (lowLeft z) (lowRight z)) =
      ∑ q : PairOn U r,W q.val.1 q.val.2 := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun z : LowIndex U r a => z.val.2.1=a ∨ z.val.2.2=a)
    (fun z => W (lowLeft z) (lowRight z))
  change (∑ z : LowGood U r a,W (lowLeft z.val) (lowRight z.val)) +
    (∑ z : LowBad U r a,W (lowLeft z.val) (lowRight z.val)) = _ at h
  rw [← h,lowBad_cancel,add_zero]
  apply Fintype.sum_bijective (lowGoodToPair U a r hU ha)
    ⟨lowGoodToPair_injective U a r hU ha,lowGoodToPair_surjective U a r hU ha⟩
  intro z
  rw [lowGood_left_val,lowGood_right_val]

/-- Exact C2 combinatorial transfer, at the fully expanded partition sum level. -/
theorem partition_parity_transfer (U : Finset α) (a b : α) (r : ℕ)
    (hU : U.card=2*r+1) (ha : a∈U) (hb : b∉U)
    (W : Finset α → Finset α → F) :
    (∑ z : HighIndex (insert b U) r b,W (highLeft z) (highRight z)) =
      ∑ z : LowIndex U r a,W (lowLeft z) (lowRight z) := by
  rw [high_partition_parity U b r hU hb,low_partition_parity U a r hU ha]

end Parity
end TopComb.ExteriorRank
