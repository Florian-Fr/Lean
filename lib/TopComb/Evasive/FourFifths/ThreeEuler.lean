module

public import TopComb.Evasive.FourFifths.ThreeTransfer

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
open Set TopComb TopComb.EvasiveProperties
namespace TopComb.Evasive.FourFifths.Three

theorem clique_union {V:Type} (S T : Set V) :
    clique (S∪T)=clique S∪(clique T∪cross S T) := by
  ext e
  obtain ⟨x,y,h,rfl⟩:=edge_cases e
  simp only [Set.mem_union,clique_pair,cross_pair]
  tauto

theorem cross_union_right {V:Type} (S T U : Set V) :
    cross S (T∪U)=cross S T∪cross S U := by
  ext e
  obtain ⟨x,y,h,rfl⟩:=edge_cases e
  simp only [Set.mem_union,cross_pair]
  tauto

theorem cross_symm {V:Type} (S T : Set V) :
    cross S T=cross T S := by
  ext e
  obtain ⟨x,y,h,rfl⟩:=edge_cases e
  simp only [cross_pair]
  tauto

theorem clique_compl {V:Type} (S : Set V) :
    (cross S Sᶜ)ᶜ=clique S∪clique Sᶜ := by
  ext e
  obtain ⟨x,y,h,rfl⟩:=edge_cases e
  simp only [Set.mem_compl_iff,Set.mem_union,clique_pair,cross_pair]
  tauto

theorem outside_eq (C A B:Type) : (cSet C A B)ᶜ=aSet C A B∪bSet C A B := by
  ext x
  rcases x with x|⟨x|x⟩ <;> simp [cSet,aSet,bSet,Function.comp_def]

theorem free_compl (C A B:Type) :
    (freeSet C A B)ᶜ = clique ((cSet C A B)ᶜ) := by
  rw [freeSet_eq,← cross_union_right,← outside_eq]
  ext e
  obtain ⟨x,y,h,rfl⟩:=edge_cases e
  simp only [Set.mem_compl_iff,Set.mem_union,clique_pair,cross_pair]
  tauto

def pick {V:Type} (b:Bool) (S:Set V) : Set V := if b then S else ∅

def fixedSet (C A B:Type) (i j l:Bool) : Set (PotentialEdge (Vert C A B)) :=
  pick i (clique (aSet C A B)) ∪ (pick j (clique (bSet C A B)) ∪ pick l (cross (aSet C A B) (bSet C A B)))

theorem fixedSet_subset (C A B:Type) (i j l:Bool) :
    fixedSet C A B i j l ⊆ clique ((cSet C A B)ᶜ) := by
  rw [outside_eq,clique_union]
  intro e he
  cases i <;> cases j <;> cases l <;> simp [fixedSet,pick] at he ⊢ <;> tauto

def pieces (C A B:Type) : Fin 3 → Set (PotentialEdge (Vert C A B))
  | 0 => clique (cSet C A B)
  | 1 => cross (cSet C A B) (aSet C A B)
  | 2 => cross (cSet C A B) (bSet C A B)

theorem q_mem_piece (C A B:Type) (e:freeSet C A B) (i:Fin 3) :
    q C A B e=i ↔ e.val ∈ pieces C A B i := by
  obtain ⟨z,rfl⟩ := (codeEquiv C A B).surjective e
  simp only [q,Function.comp_apply,Equiv.symm_apply_apply]
  rcases z with z|⟨⟨x,y⟩|⟨x,y⟩⟩
  · obtain ⟨x,y,hxy,rfl⟩ := edge_cases z
    fin_cases i <;>
      change _ ↔ (potentialEdge (show Sum.inl x ≠ (Sum.inl y:Vert C A B) from Sum.inl_injective.ne hxy))∈pieces C A B _
    all_goals simp [tag,pieces,clique_pair,cross_pair,cSet,aSet,bSet,Function.comp_def]
  · fin_cases i <;> change _ ↔ caEdge C A B x y ∈ pieces C A B _
    all_goals simp [tag,pieces,caEdge,clique_pair,cross_pair,cSet,aSet,bSet,Function.comp_def]
  · fin_cases i <;> change _ ↔ cbEdge C A B x y ∈ pieces C A B _
    all_goals simp [tag,pieces,cbEdge,clique_pair,cross_pair,cSet,aSet,bSet,Function.comp_def]

theorem piece_subset_free (C A B:Type) (i:Fin 3) :
    pieces C A B i ⊆ freeSet C A B := by
  rw [freeSet_eq]
  intro e he
  fin_cases i <;> simp [pieces] at he ⊢ <;> tauto

theorem orbitUnion_image (C A B:Type) [Fintype (freeSet C A B)] (J : Finset (Fin 3)) :
    Subtype.val '' (↑(orbitUnion (q C A B) J) : Set (freeSet C A B)) =
      ⋃ i∈J, pieces C A B i := by
  classical
  ext e
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hq := (mem_orbitUnion (q:=q C A B) (T:=J)).mp hz
    exact Set.mem_iUnion.mpr ⟨q C A B z,Set.mem_iUnion.mpr ⟨hq,(q_mem_piece _ _ _ _ _).mp rfl⟩⟩
  · intro h
    obtain ⟨i,h⟩:=Set.mem_iUnion.mp h
    obtain ⟨hi,he⟩:=Set.mem_iUnion.mp h
    let z : freeSet C A B := ⟨e,piece_subset_free _ _ _ _ he⟩
    exact ⟨z,(mem_orbitUnion (q:=q C A B) (T:=J)).mpr (by rw [(q_mem_piece _ _ _ _ _).mpr he]; exact hi),rfl⟩

section
variable {C A B:Type} [Field C]
variable (u:Cˣ) (τA:Equiv.Perm A) (τB:Equiv.Perm B)

theorem c_image (g:G u τA τB) :
    (MulAction.toPerm g : Equiv.Perm (Vert C A B)) '' cSet C A B = cSet C A B := by
  ext x
  rcases x with x|⟨x|x⟩
  · constructor
    · intro _; exact ⟨x,rfl⟩
    · intro _; exact ⟨Sum.inl (g.val.1.val.symm x),⟨_,rfl⟩,by simp [MulAction.toPerm]⟩
  · constructor
    · rintro ⟨y,⟨z,rfl⟩,h⟩; simp at h
    · rintro ⟨z,h⟩; simp at h
  · constructor
    · rintro ⟨y,⟨z,rfl⟩,h⟩; simp at h
    · rintro ⟨z,h⟩; simp at h

theorem a_image (g:G u τA τB) :
    (MulAction.toPerm g : Equiv.Perm (Vert C A B)) '' aSet C A B = aSet C A B := by
  ext x
  rcases x with x|⟨x|x⟩
  · constructor
    · rintro ⟨y,⟨z,rfl⟩,h⟩; simp at h
    · rintro ⟨z,h⟩; simp at h
  · constructor
    · intro _; exact ⟨x,rfl⟩
    · intro _; exact ⟨Sum.inr (Sum.inl (g.val.2.1.symm x)),⟨_,rfl⟩,by simp [MulAction.toPerm]⟩
  · constructor
    · rintro ⟨y,⟨z,rfl⟩,h⟩; simp at h
    · rintro ⟨z,h⟩; simp at h

theorem b_image (g:G u τA τB) :
    (MulAction.toPerm g : Equiv.Perm (Vert C A B)) '' bSet C A B = bSet C A B := by
  ext x
  rcases x with x|⟨x|x⟩
  · constructor
    · rintro ⟨y,⟨z,rfl⟩,h⟩; simp at h
    · rintro ⟨z,h⟩; simp at h
  · constructor
    · rintro ⟨y,⟨z,rfl⟩,h⟩; simp at h
    · rintro ⟨z,h⟩; simp at h
  · constructor
    · intro _; exact ⟨x,rfl⟩
    · intro _; exact ⟨Sum.inr (Sum.inr (g.val.2.2.symm x)),⟨_,rfl⟩,by simp [MulAction.toPerm]⟩

theorem fixedSet_image (g:G u τA τB) (i j l:Bool) :
    potentialEdgeEquiv (MulAction.toPerm g : Equiv.Perm (Vert C A B)) '' fixedSet C A B i j l = fixedSet C A B i j l := by
  cases i <;> cases j <;> cases l <;>
    simp only [fixedSet,pick,Bool.false_eq_true,ite_false,ite_true,Set.empty_union,Set.union_empty,Set.image_union,Set.image_empty,clique_image,cross_image,a_image u τA τB g,b_image u τA τB g]

theorem restricted_invariant (f:GraphProperty (Vert C A B)) (F:Set (PotentialEdge (Vert C A B)))
    (hF : Disjoint F (freeSet C A B))
    (hinv : ∀ g:G u τA τB, potentialEdgeEquiv (MulAction.toPerm g : Equiv.Perm (Vert C A B)) '' F=F)
    (g:G u τA τB) (S:Finset (freeSet C A B)) :
    restrictedValue f (freeSet C A B) F ↑(S.map ⟨(g•·),MulAction.injective g⟩) =
    restrictedValue f (freeSet C A B) F ↑S := by
  classical
  have hs : F \ freeSet C A B = F := sdiff_eq_left.mpr hF
  have hmap : Subtype.val '' (↑(S.map ⟨(g•·),MulAction.injective g⟩) : Set (freeSet C A B)) =
      potentialEdgeEquiv (MulAction.toPerm g : Equiv.Perm (Vert C A B)) '' (Subtype.val '' (S:Set (freeSet C A B))) := by
    rw [Finset.coe_map,Set.image_image,Set.image_image]
    rfl
  rw [restrictedValue,restrictedValue,hs,hmap]
  let e : Equiv.Perm (Vert C A B) := MulAction.toPerm g
  calc
    _ = f.value ((potentialEdgeEquiv e) '' (F ∪ Subtype.val '' (S : Set (freeSet C A B)))) := by rw [Set.image_union,hinv g]
    _ = _ := f.invariant e _

end

section Euler

variable {C A B:Type} [Field C] [Finite C] [Finite A] [Finite B] [Nonempty A] [Nonempty B]

def val (b:Bool) : ℤ := if b then 1 else 0

theorem val_mono {a b:Bool} (h:a≤b) : val a≤val b := by
  cases a <;> cases b <;> simp_all [val]
  exact (by decide : ¬ true ≤ false) h
theorem val_inj {a b:Bool} (h:val a=val b) : a=b := by cases a <;> cases b <;> simp_all [val]

def eval (f:GraphProperty (Vert C A B)) (F:Set (PotentialEdge (Vert C A B))) (J:Finset (Fin 3)) : ℤ :=
  val (f.value (F ∪ ⋃ i∈J, pieces C A B i))

theorem actual_euler (f:GraphProperty (Vert C A B)) {k p t:ℕ} (hf:DecidesWithin f k)
    (hp:p.Prime) (hc:Nat.card C=p^t)
    (hk:k<(Nat.card C).choose 2+Nat.card C*(Nat.card A+Nat.card B))
    (i j l:Bool) :
    ∑ J:Finset (Fin 3), (-1:ℤ)^J.card * eval f (fixedSet C A B i j l) J=0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (freeSet C A B)
  let : Nonempty (freeSet C A B) := ⟨(q_surj C A B 0).choose⟩
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α:=Cˣ)
  obtain ⟨τA,hA⟩ := exists_cycle A
  obtain ⟨τB,hB⟩ := exists_cycle B
  let _ := cyc_quot u τA τB
  have hcard : k<Fintype.card (freeSet C A B) := by rwa [← Nat.card_eq_fintype_card,free_card]
  let F := fixedSet C A B i j l
  have hF : Disjoint F (freeSet C A B) :=
    disjoint_left.mpr (fun e he hu => (show e∈(freeSet C A B)ᶜ from free_compl C A B ▸ fixedSet_subset C A B i j l he) hu)
  have ht := orbit_test f hf (freeSet C A B) F hcard (G:=G u τA τB)
    (Translation u τA τB) (translation_pgroup u τA τB hc)
    (q C A B) (q_surj C A B) (orbit_eq u τA τB hu hA hB)
    (restricted_invariant u τA τB f F hF (fun g=>fixedSet_image u τA τB g i j l))
  convert ht using 1
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  unfold eval val restrictedValue
  rw [orbitUnion_image,sdiff_eq_left.mpr hF]

theorem euler_expand (g : Finset (Fin 3)→ℤ) :
    (∑ J:Finset (Fin 3),(-1:ℤ)^J.card*g J) =
      g ∅-g {0}-g {1}-g {2}+g {0,1}+g {0,2}+g {1,2}-g {0,1,2} := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin 3))) =
    {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} := by decide
  rw [h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  norm_num [Finset.card_insert_of_notMem,Finset.card_singleton,Finset.card_empty]
  ring

theorem eval_empty (f:GraphProperty (Vert C A B)) (F:Set (PotentialEdge (Vert C A B))) :
    eval f F ∅=val (f.value F) := by simp [eval]
theorem eval_single (f:GraphProperty (Vert C A B)) (F:Set (PotentialEdge (Vert C A B))) (i:Fin 3) :
    eval f F {i}=val (f.value (F∪pieces C A B i)) := by simp [eval]
theorem eval_double (f:GraphProperty (Vert C A B)) (F:Set (PotentialEdge (Vert C A B))) (i j:Fin 3) :
    eval f F {i,j}=val (f.value (F∪(pieces C A B i∪pieces C A B j))) := by simp [eval]
theorem eval_triple (f:GraphProperty (Vert C A B)) (F:Set (PotentialEdge (Vert C A B))) :
    eval f F {0,1,2}=val (f.value (F∪(pieces C A B 0∪(pieces C A B 1∪pieces C A B 2)))) := by simp [eval]

/-- Actual clique-addition endpoint on three blocks. -/
theorem add_clique (f:GraphProperty (Vert C A B)) {k p t:ℕ} (hf:DecidesWithin f k)
    (hp:p.Prime) (hc:Nat.card C=p^t)
    (hk:k<(Nat.card C).choose 2+Nat.card C*(Nat.card A+Nat.card B))
    (hcut:f.value (cross (cSet C A B) (cSet C A B)ᶜ)=true)
    (hdis:f.value (clique (cSet C A B)∪clique (cSet C A B)ᶜ)=false)
    (i j l:Bool) :
    f.value (fixedSet C A B i j l∪cross (cSet C A B) (aSet C A B)) =
      f.value (fixedSet C A B i j l∪(clique (cSet C A B)∪cross (cSet C A B) (aSet C A B))) := by
  classical
  let F:=fixedSet C A B i j l
  let X:=clique (cSet C A B)
  let Y:=cross (cSet C A B) (aSet C A B)
  let Z:=cross (cSet C A B) (bSet C A B)
  have hF := fixedSet_subset C A B i j l
  have h0 : f.value F=false := by
    have hmono := f.mono (show F⊆clique (cSet C A B)∪clique (cSet C A B)ᶜ from hF.trans Set.subset_union_right)
    rw [hdis] at hmono
    cases he : f.value F <;> simp_all
    exact False.elim ((by decide : ¬ true ≤ false) hmono)
  have hx : f.value (F∪X)=false := by
    have hmono := f.mono (show F∪X ⊆ clique (cSet C A B)∪clique (cSet C A B)ᶜ from
      Set.union_subset (hF.trans Set.subset_union_right) Set.subset_union_left)
    rw [hdis] at hmono
    cases he : f.value (F∪X) <;> simp_all
    exact False.elim ((by decide : ¬ true ≤ false) hmono)
  have hcut' : f.value (Y∪Z)=true := by
    change f.value (cross (cSet C A B) (aSet C A B)∪cross (cSet C A B) (bSet C A B))=true
    rw [←cross_union_right,←outside_eq,hcut]
  have hyz : f.value (F∪(Y∪Z))=true := by
    have hmono := f.mono (Set.subset_union_right : Y∪Z ⊆ F∪(Y∪Z))
    rw [hcut'] at hmono
    cases he : f.value (F∪(Y∪Z)) <;> simp_all
    exact False.elim ((by decide : ¬ true ≤ false) hmono)
  have hxyz : f.value (F∪(X∪(Y∪Z)))=true := by
    have hmono := f.mono (show Y∪Z ⊆ F∪(X∪(Y∪Z)) from Set.subset_union_right.trans Set.subset_union_right)
    rw [hcut'] at hmono
    cases he : f.value (F∪(X∪(Y∪Z))) <;> simp_all
    exact False.elim ((by decide : ¬ true ≤ false) hmono)
  have he := actual_euler f hf hp hc hk i j l
  rw [euler_expand,eval_empty,eval_single,eval_single,eval_single,eval_double,eval_double,eval_double,eval_triple] at he
  change val (f.value F)-val (f.value (F∪X))-val (f.value (F∪Y))-val (f.value (F∪Z))+
    val (f.value (F∪(X∪Y)))+val (f.value (F∪(X∪Z)))+val (f.value (F∪(Y∪Z)))-
    val (f.value (F∪(X∪(Y∪Z))))=0 at he
  rw [h0,hx,hyz,hxyz] at he
  have h1 := val_mono (f.mono (Set.union_subset_union_right F Set.subset_union_right : F∪Y⊆F∪(X∪Y)))
  have h2 := val_mono (f.mono (Set.union_subset_union_right F Set.subset_union_right : F∪Z⊆F∪(X∪Z)))
  change f.value (F∪Y)=f.value (F∪(X∪Y))
  apply val_inj
  norm_num [val] at he h1 h2 ⊢
  omega

end Euler

section Two
variable (C A:Type)

theorem bSet_empty : bSet C A PEmpty=∅ := by
  ext e
  simp [bSet,Function.comp_def]

theorem aSet_compl : aSet C A PEmpty=(cSet C A PEmpty)ᶜ := by
  rw [outside_eq,bSet_empty,Set.union_empty]

theorem tag_ne_two (e:FreeCode C A PEmpty) : tag C A PEmpty e ≠ 2 := by
  rcases e with e|⟨e|⟨x,y⟩⟩
  · simp [tag]
  · simp [tag]
  · exact y.elim

theorem q_ne_two (e:freeSet C A PEmpty) : q C A PEmpty e ≠ 2 :=
  tag_ne_two C A _

def qTwo (e:freeSet C A PEmpty) : Fin 2 :=
  ⟨(q C A PEmpty e).val,by
    have h := q_ne_two C A e
    have he := (q C A PEmpty e).isLt
    by_contra hn
    apply h
    apply Fin.ext
    omega⟩

theorem qTwo_cast (e:freeSet C A PEmpty) :
    Fin.castLE (by decide : 2≤3) (qTwo C A e) = q C A PEmpty e := rfl

theorem qTwo_surj [Nontrivial C] [Nonempty A] :
    Function.Surjective (qTwo C A) := by
  intro i
  fin_cases i
  · obtain ⟨x,y,hxy⟩ := exists_pair_ne C
    exact ⟨codeEquiv C A PEmpty (.inl (potentialEdge hxy)),by
      apply Fin.ext
      simp [qTwo,q,tag]⟩
  · exact ⟨codeEquiv C A PEmpty (.inr (.inl (Classical.choice (inferInstance:Nonempty C),Classical.choice (inferInstance:Nonempty A)))),by
      apply Fin.ext
      simp [qTwo,q,tag]⟩

theorem orbitTwo_eq [Field C] (u:Cˣ) (τA:Equiv.Perm A)
    (hu : ∀ z:Cˣ,z∈Subgroup.zpowers u)
    (hA : ∀ x y:A,∃ i:ℤ,(τA^i) x=y)
    (e f:freeSet C A PEmpty) :
    qTwo C A e=qTwo C A f ↔ ∃g:G u τA (1:Equiv.Perm PEmpty.{1}),g•e=f := by
  rw [←orbit_eq u τA (1:Equiv.Perm PEmpty.{1}) hu hA (fun x _=>x.elim)]
  constructor
  · intro h; exact congrArg (Fin.castLE (by decide : 2≤3)) h
  · intro h; apply Fin.ext; exact congrArg (fun i : Fin 3 => i.val) h

def piecesTwo : Fin 2→Set (PotentialEdge (Vert C A PEmpty))
  | 0 => clique (cSet C A PEmpty)
  | 1 => cross (cSet C A PEmpty) (aSet C A PEmpty)

theorem piecesTwo_eq (i:Fin 2) :
    piecesTwo C A i=pieces C A PEmpty (Fin.castLE (by decide:2≤3) i) := by fin_cases i <;> rfl

theorem orbitTwoUnion_image [Fintype (freeSet C A PEmpty)] (J:Finset (Fin 2)) :
    Subtype.val '' (↑(orbitUnion (qTwo C A) J) : Set (freeSet C A PEmpty)) = ⋃ i∈J, piecesTwo C A i := by
  classical
  ext e
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hq := (mem_orbitUnion (q:=qTwo C A) (T:=J)).mp hz
    have hpiece : z.val∈piecesTwo C A (qTwo C A z) := by
      rw [piecesTwo_eq,qTwo_cast]
      exact (q_mem_piece _ _ _ _ _).mp rfl
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hq,hpiece⟩⟩
  · intro h
    obtain ⟨i,h⟩:=Set.mem_iUnion.mp h
    obtain ⟨hi,he⟩:=Set.mem_iUnion.mp h
    rw [piecesTwo_eq] at he
    let z : freeSet C A PEmpty := ⟨e,piece_subset_free _ _ _ _ he⟩
    have hq := (q_mem_piece _ _ _ z _).mpr he
    have hq' : qTwo C A z=i := Fin.ext (congrArg (fun i : Fin 3 => i.val) hq)
    exact ⟨z,(mem_orbitUnion (q:=qTwo C A) (T:=J)).mpr (hq' ▸ hi),rfl⟩

variable [Field C] [Finite C] [Finite A] [Nonempty A]

def evalTwo (f:GraphProperty (Vert C A PEmpty)) (J:Finset (Fin 2)) : ℤ :=
  val (f.value (⋃ i∈J,piecesTwo C A i))

theorem actual_eulerTwo (f:GraphProperty (Vert C A PEmpty)) {k p t:ℕ} (hf:DecidesWithin f k)
    (hp:p.Prime) (hc:Nat.card C=p^t)
    (hk:k<(Nat.card C).choose 2+Nat.card C*Nat.card A) :
    ∑ J : Finset (Fin 2), (-1:ℤ)^J.card*evalTwo C A f J=0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (freeSet C A PEmpty)
  let : Nonempty (freeSet C A PEmpty) := ⟨(qTwo_surj C A 0).choose⟩
  obtain ⟨u,hu⟩:=IsCyclic.exists_generator (α:=Cˣ)
  obtain ⟨τA,hA⟩:=exists_cycle A
  let τB : Equiv.Perm PEmpty.{1} := 1
  let _ := cyc_quot u τA τB
  have hcard : k<Fintype.card (freeSet C A PEmpty) := by
    rw [←Nat.card_eq_fintype_card,free_card]
    simpa using hk
  have ht := orbit_test f hf (freeSet C A PEmpty) ∅ hcard (G:=G u τA τB)
    (Translation u τA τB) (translation_pgroup u τA τB hc)
    (qTwo C A) (qTwo_surj C A) (orbitTwo_eq C A u τA hu hA)
    (restricted_invariant u τA τB f ∅ (by simp) (fun _ =>Set.image_empty _))
  convert ht using 1
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  unfold evalTwo val restrictedValue
  rw [orbitTwoUnion_image,Set.empty_sdiff,Set.empty_union]

theorem eulerTwo_expand (g:Finset (Fin 2)→ℤ) :
    (∑ J:Finset (Fin 2),(-1:ℤ)^J.card*g J)=g ∅-g {0}-g {1}+g {0,1} := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin 2))) = {∅,{0},{1},{0,1}} := by decide
  rw [h]
  simp (disch:=decide) only [Finset.sum_insert,Finset.sum_singleton]
  norm_num [Finset.card_insert_of_notMem,Finset.card_singleton,Finset.card_empty]
  ring

theorem clique_cut_compl {V:Type} (S:Set V) :
    (clique S∪cross S Sᶜ)ᶜ=clique Sᶜ := by
  ext e
  obtain ⟨x,y,h,rfl⟩:=edge_cases e
  simp only [Set.mem_compl_iff,Set.mem_union,clique_pair,cross_pair]
  tauto

theorem automatic_cut_one (f:GraphProperty (Vert C A PEmpty)) {k p t:ℕ}
    (hf:DecidesWithin f k) (hp:p.Prime) (hc:Nat.card C=p^t)
    (hk:k<(Nat.card C).choose 2+Nat.card C*Nat.card A)
    (hC:f.value (clique (cSet C A PEmpty))=false)
    (hA:f.dual.value (clique (cSet C A PEmpty)ᶜ)=false) :
    f.value (cross (cSet C A PEmpty) (cSet C A PEmpty)ᶜ)=true := by
  classical
  let X:=clique (cSet C A PEmpty)
  let Y:=cross (cSet C A PEmpty) (cSet C A PEmpty)ᶜ
  have hY : f.value (X∪Y)=true := by
    have he : (clique (cSet C A PEmpty)ᶜ)ᶜ=X∪Y := by
      rw [←clique_cut_compl,compl_compl]
    change Bool.not (f.value ((clique (cSet C A PEmpty)ᶜ)ᶜ))=false at hA
    rw [he] at hA
    simpa using hA
  have he := actual_eulerTwo C A f hf hp hc hk
  rw [eulerTwo_expand] at he
  simp [evalTwo,piecesTwo,aSet_compl,f.empty,hC] at he
  change -val (f.value Y)+val (f.value (X∪Y))=0 at he
  rw [hY] at he
  cases h:f.value Y <;> simp_all [val]

end Two

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.clique_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.clique_union
/-- info: 'TopComb.Evasive.FourFifths.Three.clique_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.clique_compl
/-- info: 'TopComb.Evasive.FourFifths.Three.free_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.free_compl
/-- info: 'TopComb.Evasive.FourFifths.Three.fixedSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.fixedSet_subset
/-- info: 'TopComb.Evasive.FourFifths.Three.q_mem_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.q_mem_piece
/-- info: 'TopComb.Evasive.FourFifths.Three.orbitUnion_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.orbitUnion_image
/-- info: 'TopComb.Evasive.FourFifths.Three.restricted_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.restricted_invariant
/-- info: 'TopComb.Evasive.FourFifths.Three.actual_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.actual_euler
/-- info: 'TopComb.Evasive.FourFifths.Three.euler_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.euler_expand
/-- info: 'TopComb.Evasive.FourFifths.Three.add_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.add_clique
/-- info: 'TopComb.Evasive.FourFifths.Three.orbitTwo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.orbitTwo_eq
/-- info: 'TopComb.Evasive.FourFifths.Three.actual_eulerTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.actual_eulerTwo
/-- info: 'TopComb.Evasive.FourFifths.Three.automatic_cut_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.automatic_cut_one
