module

public import TopComb.Evasive.FourFifths.OrbitTopology
public import TopComb.Evasive.FourFifths.MarkedCore
public import TopComb.Evasive.FourFifths.ThreeTransfer
public import TopComb.EvasiveProperties.SixVertices
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
open Set Finset TopComb
open TopComb.EvasiveProperties
open TopComb.Evasive.FiveBlocks
namespace TopComb.Evasive.FourFifths
namespace Blocks

abbrev Vtx (A R : Type) := (Fin 5 × A) ⊕ R

theorem exists_edge_endpoints {V : Type} (e : PotentialEdge V) :
    ∃ x y : V, ∃ h : x≠y, potentialEdge h=e := by
  obtain ⟨s,hs⟩:=e
  induction s using Sym2.inductionOn with
  | _ x y =>
    have h : x≠y := by simpa using hs
    exact ⟨x,y,h,rfl⟩

def edgeAt {A R : Type} (t : Fin 10 × A × A) : PotentialEdge (Vtx A R) :=
  potentialEdge (x:=.inl ((pairOf t.1).1,t.2.1)) (y:=.inl ((pairOf t.1).2,t.2.2))
    (fun h => pairOf_ne t.1 (congrArg Prod.fst (Sum.inl.inj h)))

theorem edgeAt_inj {A R : Type} : Function.Injective (edgeAt (A:=A) (R:=R)) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
  have hh := congrArg Subtype.val h
  change s((Sum.inl ((pairOf i).1,a) : Vtx A R),Sum.inl ((pairOf i).2,b)) =
    s(Sum.inl ((pairOf j).1,c),Sum.inl ((pairOf j).2,d)) at hh
  rcases Sym2.eq_iff.mp hh with ⟨he1,he2⟩ | ⟨he1,he2⟩
  · have h1 := Sum.inl.inj he1
    have h2 := Sum.inl.inj he2
    have h1' : (pairOf i).1=(pairOf j).1 := congrArg (fun z : Fin 5 × A => z.1) h1
    have h2' : (pairOf i).2=(pairOf j).2 := congrArg (fun z : Fin 5 × A => z.1) h2
    have hij : i=j := edgeOf_inj (Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨h1',h2'⟩)))
    have hac : a=c := congrArg Prod.snd h1
    have hbd : b=d := congrArg Prod.snd h2
    exact Prod.ext hij (Prod.ext hac hbd)
  · have h1 := Sum.inl.inj he1
    have h2 := Sum.inl.inj he2
    have hij : i=j := edgeOf_inj (Subtype.ext (Sym2.eq_iff.mpr (Or.inr
      ⟨congrArg (fun z : Fin 5 × A => z.1) h1,congrArg (fun z : Fin 5 × A => z.1) h2⟩)))
    subst j
    exact False.elim (pairOf_ne i (congrArg (fun z : Fin 5 × A => z.1) h1))

def freeEdges (A R : Type) : Set (PotentialEdge (Vtx A R)) :=
  Set.range (edgeAt (A:=A) (R:=R))

def freeEquiv (A R : Type) : (Fin 10 × A × A) ≃ freeEdges A R :=
  Equiv.ofInjective edgeAt edgeAt_inj

theorem free_card {A R : Type} [Fintype A] [Fintype (freeEdges A R)] :
    Fintype.card (freeEdges A R) = 10*(Fintype.card A)^2 := by
  rw [← Fintype.card_congr (freeEquiv A R),Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,pow_two]

def freeLabel {A R : Type} (e : freeEdges A R) : Fin 10 :=
  ((freeEquiv A R).symm e).1

def edgeAtFree {A R : Type} (i : Fin 10) (a b : A) : freeEdges A R := freeEquiv A R (i,a,b)
@[simp] theorem freeLabel_edgeAtFree {A R : Type} (i : Fin 10) (a b : A) :
    freeLabel (edgeAtFree (R:=R) i a b) = i := by simp [edgeAtFree,freeLabel]

theorem freeLabel_surj {A R : Type} [Nonempty A] :
    Function.Surjective (freeLabel (A:=A) (R:=R)) := by
  intro i
  let a : A := Classical.choice inferInstance
  exact ⟨edgeAtFree i a a,freeLabel_edgeAtFree i a a⟩

theorem freeEdges_iff {A R : Type} (e : PotentialEdge (Vtx A R)) :
    e∈freeEdges A R ↔ ∃ (i j : Fin 5) (a b : A), ∃ (h:i≠j),
      e=potentialEdge (x:=.inl (i,a)) (y:=.inl (j,b))
        (fun h' => h (congrArg Prod.fst (Sum.inl.inj h'))) := by
  constructor
  · rintro ⟨⟨k,a,b⟩,rfl⟩
    exact ⟨_,_,a,b,pairOf_ne k,rfl⟩
  · rintro ⟨i,j,a,b,h,rfl⟩
    let k := edgeEquiv.symm (potentialEdge h)
    have hk : edgeEquiv k = potentialEdge h := edgeEquiv.apply_symm_apply _
    have hkv := congrArg Subtype.val hk
    change s((pairOf k).1,(pairOf k).2)=s(i,j) at hkv
    rcases Sym2.eq_iff.mp hkv with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨(k,a,b),Subtype.ext (Sym2.eq_iff.mpr (Or.inl
        ⟨congrArg Sum.inl (Prod.ext h1 rfl),congrArg Sum.inl (Prod.ext h2 rfl)⟩))⟩
    · exact ⟨(k,b,a),Subtype.ext (Sym2.eq_iff.mpr (Or.inr
        ⟨congrArg Sum.inl (Prod.ext h1 rfl),congrArg Sum.inl (Prod.ext h2 rfl)⟩))⟩

section Translate
variable {A R : Type} [AddCommGroup A]

abbrev Trans (A : Type) [AddCommGroup A] := Multiplicative (Fin 5→A)

@[instance_reducible] def transAction : MulAction (Trans A) (Vtx A R) where
  smul g v := match v with
    | .inl (i,x) => .inl (i,Multiplicative.toAdd g i+x)
    | .inr r => .inr r
  one_smul := by
    rintro (⟨i,x⟩|r)
    · change Sum.inl (i,0+x) = (Sum.inl (i,x) : Vtx A R)
      simp
    · rfl
  mul_smul := by
    rintro g h (⟨i,x⟩|r)
    · change Sum.inl (i,g.toAdd i+h.toAdd i+x) = (Sum.inl (i,g.toAdd i+(h.toAdd i+x)) : Vtx A R)
      rw [add_assoc]
    · rfl

attribute [local instance] transAction

theorem trans_inl (g : Trans A) (i : Fin 5) (a : A) :
    g • (Sum.inl (i,a) : Vtx A R)=.inl (i,g.toAdd i+a) := rfl
theorem trans_inr (g : Trans A) (r : R) :
    g • (Sum.inr r : Vtx A R)=.inr r := rfl

theorem trans_edgeAt (g : Trans A) (i : Fin 10) (a b : A) :
    g • edgeAt (R:=R) (i,a,b) =
    edgeAt (i,g.toAdd (pairOf i).1+a,g.toAdd (pairOf i).2+b) := by
  unfold edgeAt
  rw [smul_potentialEdge]

@[instance_reducible] def transFreeAction : MulAction (Trans A) (freeEdges A R) where
  smul g e := ⟨g•e.val,by
    obtain ⟨⟨i,a,b⟩,he⟩:=e.property
    rw [←he,trans_edgeAt]
    exact ⟨_,rfl⟩⟩
  one_smul e := Subtype.ext (one_smul _ _)
  mul_smul g h e := Subtype.ext (mul_smul g h e.val)
attribute [local instance] transFreeAction

theorem transFree_edgeAt (g : Trans A) (i : Fin 10) (a b : A) :
    g • edgeAtFree (R:=R) i a b =
    edgeAtFree i (g.toAdd (pairOf i).1+a) (g.toAdd (pairOf i).2+b) := by
  apply Subtype.ext
  exact trans_edgeAt _ _ _ _

theorem freeLabel_orbits (x y : freeEdges A R) :
    freeLabel x = freeLabel y ↔ ∃g : Trans A,g•x=y := by
  obtain ⟨⟨i,a,b⟩,rfl⟩ := (freeEquiv A R).surjective x
  obtain ⟨⟨j,c,d⟩,rfl⟩ := (freeEquiv A R).surjective y
  change freeLabel (edgeAtFree i a b)=freeLabel (edgeAtFree j c d) ↔ _
  rw [freeLabel_edgeAtFree,freeLabel_edgeAtFree]
  constructor
  · rintro rfl
    let g : Trans A := Multiplicative.ofAdd (fun k => if k=(pairOf i).1 then c-a else d-b)
    refine ⟨g,?_⟩
    change g•edgeAtFree i a b = edgeAtFree i c d
    rw [transFree_edgeAt]
    simp [g,Ne.symm (pairOf_ne i)]
  · rintro ⟨g,hg⟩
    change g•edgeAtFree i a b=edgeAtFree j c d at hg
    rw [transFree_edgeAt] at hg
    simpa only [freeLabel_edgeAtFree] using congrArg freeLabel hg


open Classical in
def blockAdj (S : Set A) (H : Finset E) (X : Finset (Fin 5)) :
    Vtx A R → Vtx A R → Prop
  | .inl (i,a),.inl (j,b) =>
    if h : i≠j then potentialEdge h∈H else
      a≠b ∧ (b-a∈S ∨ a-b∈S)
  | .inl (i,_),.inr _ => i∈X
  | .inr _,.inl (i,_) => i∈X
  | .inr _,.inr _ => False

theorem blockAdj_symm (S : Set A) (H : Finset E) (X : Finset (Fin 5)) :
    Std.Symm (blockAdj (R:=R) S H X) := by
  constructor
  rintro (⟨i,a⟩|r) (⟨j,b⟩|s) h
  · by_cases hij : i=j
    · simpa [blockAdj,hij,ne_comm,or_comm] using h
    · have eq : potentialEdge (Ne.symm hij) = potentialEdge hij :=
        Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))
      simpa [blockAdj,hij,Ne.symm hij,eq] using h
  · exact h
  · exact h
  · exact h

theorem blockAdj_irrefl (S : Set A) (H : Finset E) (X : Finset (Fin 5)) :
    Std.Irrefl (blockAdj (R:=R) S H X) := by
  constructor
  rintro (⟨i,a⟩|r) <;> simp [blockAdj]

def blockGraph (S : Set A) (H : Finset E) (X : Finset (Fin 5)) : SimpleGraph (Vtx A R) :=
  ⟨blockAdj S H X,blockAdj_symm _ _ _,blockAdj_irrefl _ _ _⟩

abbrev blockEdges (S : Set A) (H : Finset E) (X : Finset (Fin 5)) : Set (PotentialEdge (Vtx A R)) :=
  edgeOracle (blockGraph S H X)

theorem blockEdges_mono {S S' : Set A} {H H' : Finset E} {X X' : Finset (Fin 5)}
    (hS:S⊆S') (hH:H⊆H') (hX:X⊆X') :
    blockEdges (R:=R) S H X ⊆ blockEdges S' H' X' := by
  intro e he
  obtain ⟨x,y,hxy,rfl⟩:=exists_edge_endpoints e
  change blockAdj S H X x y at he
  change blockAdj S' H' X' x y
  rcases x with ⟨i,a⟩|r <;> rcases y with ⟨j,b⟩|s
  · by_cases hij:i≠j
    · rw [blockAdj,dite_eq_left hij] at he ⊢
      exact hH he
    · rw [blockAdj,dite_eq_right hij] at he ⊢
      exact ⟨he.1,he.2.elim (fun h=>Or.inl (hS h)) (fun h=>Or.inr (hS h))⟩
  · exact hX he
  · exact hX he
  · exact he

theorem edgeAt_mem_blockEdges (S : Set A) (H : Finset E) (X : Finset (Fin 5))
    (i : Fin 10) (a b : A) :
    edgeAt (R:=R) (i,a,b)∈blockEdges S H X ↔ edgeEquiv i∈H := by
  change blockAdj (R:=R) S H X (.inl ((pairOf i).1,a)) (.inl ((pairOf i).2,b)) ↔ _
  simp [blockAdj,pairOf_ne i,edgeOf]

theorem fixed_disjoint_free (S : Set A) (X : Finset (Fin 5)) :
    Disjoint (blockEdges (R:=R) S ∅ X) (freeEdges A R) := by
  refine Set.disjoint_left.mpr fun e he hfree=> ?_
  obtain ⟨⟨i,a,b⟩,rfl⟩:=hfree
  exact Finset.notMem_empty _ ((edgeAt_mem_blockEdges S ∅ X i a b).mp he)

theorem blockEdges_restrict (S : Set A) (X : Finset (Fin 5)) (T : Finset (Fin 10))
    [Fintype (freeEdges A R)] :
    blockEdges (R:=R) S (T.map edgeEquiv.toEmbedding) X =
      (blockEdges S ∅ X \ freeEdges A R) ∪
      Subtype.val '' (orbitUnion (freeLabel (A:=A) (R:=R)) T : Set (freeEdges A R)) := by
  ext e
  by_cases hfree : e∈freeEdges A R
  · obtain ⟨⟨i,a,b⟩,rfl⟩ := hfree
    rw [edgeAt_mem_blockEdges]
    simp only [Finset.mem_map,Equiv.toEmbedding_apply,Equiv.apply_eq_iff_eq]
    simp only [Set.mem_union,Set.mem_sdiff,show edgeAt (R:=R) (i,a,b)∈freeEdges A R from ⟨_,rfl⟩,
      not_true_eq_false,and_false,false_or]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨edgeAtFree j a b,mem_orbitUnion.mpr (by simpa using hj),rfl⟩
    · rintro ⟨z,hz,hze⟩
      have eq : z=edgeAtFree (R:=R) i a b := Subtype.ext hze
      subst z
      exact ⟨i,by simpa using mem_orbitUnion.mp hz,rfl⟩
  · have hr : e ∉ Subtype.val '' (orbitUnion (freeLabel (A:=A) (R:=R)) T : Set (freeEdges A R)) := by
      rintro ⟨z,_,rfl⟩
      exact hfree z.property
    simp only [Set.mem_union,Set.mem_sdiff,hfree,not_false_eq_true,and_true,hr,or_false]
    obtain ⟨x,y,hxy,rfl⟩ := exists_edge_endpoints e
    rcases x with ⟨i,a⟩|r <;> rcases y with ⟨j,b⟩|s
    · have h : i=j := by
        by_contra hh
        exact hfree (freeEdges_iff _ |>.mpr ⟨i,j,a,b,hh,rfl⟩)
      change blockAdj (R:=R) S _ X (.inl (i,a)) (.inl (j,b)) ↔ blockAdj (R:=R) S ∅ X (.inl (i,a)) (.inl (j,b))
      simp [blockAdj,h]
    · rfl
    · rfl
    · rfl

theorem blockEdges_smul_iff (g : Trans A) (S : Set A) (H : Finset E)
    (X : Finset (Fin 5)) (e : PotentialEdge (Vtx A R)) :
    g•e∈blockEdges S H X ↔ e∈blockEdges S H X := by
  obtain ⟨x,y,hxy,rfl⟩ := exists_edge_endpoints e
  rw [smul_potentialEdge]
  change blockAdj S H X (g•x) (g•y) ↔ blockAdj S H X x y
  rcases x with ⟨i,a⟩|r <;> rcases y with ⟨j,b⟩|s
  · rw [trans_inl,trans_inl]
    by_cases hij:i≠j
    · rw [blockAdj,blockAdj,dite_eq_left hij,dite_eq_left hij]
    · have h : i=j := not_ne_iff.mp hij
      subst j
      simp [blockAdj,add_sub_add_left_eq_sub]
  · rfl
  · rfl
  · rfl

theorem restricted_translation_invariant (f : GraphProperty (Vtx A R))
    (S : Set A) (X : Finset (Fin 5)) (g : Trans A)
    (J : Finset (freeEdges A R)) :
    restrictedValue f (freeEdges A R) (blockEdges S ∅ X)
      (J.map ⟨(g•·),MulAction.injective g⟩ : Finset (freeEdges A R)) =
    restrictedValue f (freeEdges A R) (blockEdges S ∅ X) J := by
  let U := freeEdges A R
  let F := blockEdges (R:=R) S ∅ X
  let e : Equiv.Perm (Vtx A R) := MulAction.toPerm g
  have hF : (potentialEdgeEquiv e) '' F = F := by
    ext x
    obtain ⟨y,rfl⟩ := (potentialEdgeEquiv e).surjective x
    rw [(potentialEdgeEquiv e).injective.mem_set_image]
    rw [←smul_eq_potentialEdgeEquiv]
    exact (blockEdges_smul_iff g S ∅ X y).symm
  have hU : (potentialEdgeEquiv e) '' U = U := by
    ext x
    obtain ⟨y,rfl⟩ := (potentialEdgeEquiv e).surjective x
    rw [(potentialEdgeEquiv e).injective.mem_set_image]
    rw [←smul_eq_potentialEdgeEquiv]
    constructor
    · intro hy; exact (g • (⟨y,hy⟩ : U)).property
    · intro hy
      have h := (g⁻¹ • (⟨g•y,hy⟩ : U)).property
      change g⁻¹ • (g•y)∈U at h
      simpa using h
  have hJ : (potentialEdgeEquiv e) '' (Subtype.val '' (J : Set U)) =
      Subtype.val '' ((J.map ⟨(g•·),MulAction.injective g⟩ : Finset U) : Set U) := by
    rw [Set.image_image]
    ext x
    simp only [Set.mem_image,Finset.mem_coe,Finset.mem_map,Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨g•y,⟨y,hy,rfl⟩,?_⟩
      change g•y.val=potentialEdgeEquiv e y.val
      exact smul_eq_potentialEdgeEquiv g y.val
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,(smul_eq_potentialEdgeEquiv g y.val).symm⟩
  have hfull : (potentialEdgeEquiv e) '' ((F\U) ∪ Subtype.val '' (J : Set U)) =
      (F\U) ∪ Subtype.val '' ((J.map ⟨(g•·),MulAction.injective g⟩ : Finset U) : Set U) := by
    rw [Set.image_union,Set.image_sdiff (potentialEdgeEquiv e).injective F U,hF,hU,hJ]
  exact (congrArg f.value hfull).symm.trans (f.invariant e _)


theorem trans_isPGroup [Fintype A] {p t : ℕ} (hA : Fintype.card A=p^t) :
    IsPGroup p (Trans A) := by
  apply IsPGroup.of_card (n:=t*5)
  change Nat.card (Fin 5→A)=p^(t*5)
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=A),Nat.card_fin,hA,pow_mul]

def blockValue (f : GraphProperty (Vtx A R)) (S : Set A) : Value :=
  fun H X => f.value (blockEdges S H X)

theorem block_restricted_value (f : GraphProperty (Vtx A R)) (S : Set A)
    (X : Finset (Fin 5)) [Fintype (freeEdges A R)] (T : Finset (Fin 10)) :
    restrictedValue f (freeEdges A R) (blockEdges S ∅ X)
      (orbitUnion freeLabel T : Finset (freeEdges A R)) =
      blockValue f S (T.map edgeEquiv.toEmbedding) X := by
  exact congrArg f.value (blockEdges_restrict S X T).symm

open Classical in
theorem block_hZero {f : GraphProperty (Vtx A R)} {d : ℕ}
    (hf : DecidesWithin f d) [Fintype A] [Fintype R]
    (hd : d<10*(Fintype.card A)^2) {p t : ℕ} [Fact p.Prime]
    (hA : Fintype.card A = p^t)
    (S : Set A) (X : Finset (Fin 5)) (hX : blockValue f S ∅ X=false)
    {k : ℕ} (hk : 0<k) :
    SetChain.HZero ℚ {T : Finset (Fin 10) | blockValue f S (T.map edgeEquiv.toEmbedding) X=false} k := by
  let U := freeEdges A R
  let : Fintype U := Fintype.ofFinite _
  let : Nonempty U := ⟨edgeAtFree 0 0 0⟩
  have hE := block_restricted_value f S X ∅
  rw [orbitUnion_empty,Finset.map_empty,hX] at hE
  have hh := restriction_orbit_hZero f hf U (blockEdges S ∅ X)
    (by rwa [free_card]) (by simpa using hE) (trans_isPGroup hA) freeLabel
    freeLabel_surj freeLabel_orbits (restricted_translation_invariant f S X) hk
  convert hh using 1
  ext T
  change blockValue f S (T.map edgeEquiv.toEmbedding) X = false ↔
    restrictedValue f (freeEdges A R) (blockEdges S ∅ X) (orbitUnion freeLabel T : Finset (freeEdges A R)) = false
  rw [block_restricted_value]


theorem block_perm_adj (S : Set A) (H : Finset E) (X : Finset (Fin 5))
    (e : Equiv.Perm (Fin 5)) (x y : Vtx A R) :
    blockAdj S (H.map (potentialEdgeEquiv e).toEmbedding) (X.map e.toEmbedding)
      ((Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl A)) (Equiv.refl R)) x)
      ((Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl A)) (Equiv.refl R)) y)
        ↔ blockAdj S H X x y := by
  rcases x with ⟨i,a⟩|r <;> rcases y with ⟨j,b⟩|s
  · change blockAdj (R:=R) S (H.map (potentialEdgeEquiv e).toEmbedding) (X.map e.toEmbedding)
      (.inl (e i,a)) (.inl (e j,b)) ↔ blockAdj S H X (.inl (i,a)) (.inl (j,b))
    by_cases h:i≠j
    · have h' : e i≠e j := e.injective.ne h
      rw [blockAdj,blockAdj,dite_eq_left h',dite_eq_left h]
      rw [←potentialEdgeEquiv_potentialEdge e h]
      simp
    · have eq:i=j := not_ne_iff.mp h
      subst j
      simp [blockAdj]
  · change e i∈X.map e.toEmbedding ↔ i∈X
    simp
  · change e j∈X.map e.toEmbedding ↔ j∈X
    simp
  · rfl

theorem blockValue_invariant (f : GraphProperty (Vtx A R)) (S : Set A)
    (H : Finset E) (X : Finset (Fin 5)) (e : Equiv.Perm (Fin 5)) :
    blockValue f S (H.map (potentialEdgeEquiv e).toEmbedding) (X.map e.toEmbedding) =
      blockValue f S H X := by
  let e' := Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl A)) (Equiv.refl R)
  have heq : potentialEdgeEquiv e' '' blockEdges S H X =
      blockEdges S (H.map (potentialEdgeEquiv e).toEmbedding) (X.map e.toEmbedding) := by
    ext z
    obtain ⟨w,rfl⟩ := (potentialEdgeEquiv e').surjective z
    rw [(potentialEdgeEquiv e').injective.mem_set_image]
    obtain ⟨x,y,hxy,rfl⟩ := exists_edge_endpoints w
    rw [potentialEdgeEquiv_potentialEdge]
    exact (block_perm_adj S H X e x y).symm
  exact (congrArg f.value heq).symm.trans (f.invariant e' _)

open Classical in
def swapFun (j : Fin 5) (emb : R ↪ A) : Vtx A R → Vtx A R
  | .inr r => .inl (j,emb r)
  | .inl (i,a) => if i=j then
      if h : a∈Set.range emb then .inr (Classical.choose h) else .inl (i,a)
    else .inl (i,a)

theorem swapFun_inr (j : Fin 5) (emb : R ↪ A) (r : R) :
    swapFun j emb (.inr r)=.inl (j,emb r) := rfl

theorem swapFun_inl_ne (j : Fin 5) (emb : R ↪ A) (i : Fin 5) (a : A) (h : i≠j) :
    swapFun j emb (.inl (i,a))=.inl (i,a) := by simp [swapFun,h]

theorem swapFun_inl_notrange (j : Fin 5) (emb : R ↪ A) (a : A) (h : a∉Set.range emb) :
    swapFun j emb (.inl (j,a))=.inl (j,a) := by
  simp only [swapFun,ite_true]
  rw [dite_eq_right h]

theorem swapFun_inl_range (j : Fin 5) (emb : R ↪ A) (r : R) :
    swapFun j emb (.inl (j,emb r))=.inr r := by
  simp only [swapFun,ite_true]
  have h : emb r∈Set.range emb := ⟨r,rfl⟩
  rw [dite_eq_left h]
  congr 1
  exact emb.injective (Classical.choose_spec h)

theorem swapFun_involutive (j : Fin 5) (emb : R ↪ A) :
    Function.Involutive (swapFun j emb) := by
  rintro (⟨i,a⟩|r)
  · by_cases hi:i=j
    · subst i
      by_cases ha:a∈Set.range emb
      · obtain ⟨r,rfl⟩:=ha
        rw [swapFun_inl_range,swapFun_inr]
      · rw [swapFun_inl_notrange _ _ _ ha,swapFun_inl_notrange _ _ _ ha]
    · rw [swapFun_inl_ne _ _ _ _ hi,swapFun_inl_ne _ _ _ _ hi]
  · rw [swapFun_inr,swapFun_inl_range]

def swapPerm (j : Fin 5) (emb : R ↪ A) : Equiv.Perm (Vtx A R) :=
  ⟨swapFun j emb,swapFun j emb,swapFun_involutive j emb,swapFun_involutive j emb⟩

theorem neighbor_mem {H : Finset E} {i j : Fin 5} (h:j≠i) :
    i∈neighbors H j ↔ potentialEdge h∈H := by
  simp [neighbors,h]

theorem starTo_mem {X : Finset (Fin 5)} {i j : Fin 5} (h:j≠i) (hi:i∈X) :
    potentialEdge h∈starTo X j := by
  apply Finset.mem_biUnion.mpr
  exact ⟨i,hi,by simp [h]⟩

theorem block_move_adj (j : Fin 5) (emb : R ↪ A) (H : Finset E) (X : Finset (Fin 5))
    (hj:j∉X) (x y : Vtx A R)
    (hxy : blockAdj ∅ H X x y) :
    blockAdj ∅ (H∪starTo X j) (neighbors H j) (swapFun j emb x) (swapFun j emb y) := by
  classical
  rcases x with ⟨i,a⟩|r <;> rcases y with ⟨k,b⟩|s
  · have hik : i≠k := by
      intro he
      subst k
      simp [blockAdj] at hxy
    rw [blockAdj,dite_eq_left hik] at hxy
    by_cases hi:i=j
    · subst i
      rw [swapFun_inl_ne _ _ _ _ (Ne.symm hik)]
      by_cases ha:a∈Set.range emb
      · obtain ⟨r,rfl⟩ := ha
        rw [swapFun_inl_range]
        exact (neighbor_mem hik).mpr hxy
      · rw [swapFun_inl_notrange _ _ _ ha]
        rw [blockAdj,dite_eq_left hik]
        exact Finset.mem_union_left _ hxy
    · rw [swapFun_inl_ne _ _ _ _ hi]
      by_cases hk:k=j
      · subst k
        by_cases hb:b∈Set.range emb
        · obtain ⟨r,rfl⟩ := hb
          rw [swapFun_inl_range]
          apply (neighbor_mem (Ne.symm hik)).mpr
          have he : potentialEdge (Ne.symm hik)=potentialEdge hik :=
            Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))
          rwa [he]
        · rw [swapFun_inl_notrange _ _ _ hb]
          rw [blockAdj,dite_eq_left hik]
          exact Finset.mem_union_left _ hxy
      · rw [swapFun_inl_ne _ _ _ _ hk,blockAdj,dite_eq_left hik]
        exact Finset.mem_union_left _ hxy
  · change i∈X at hxy
    have hi:i≠j := fun he=>hj (he ▸ hxy)
    rw [swapFun_inl_ne _ _ _ _ hi,swapFun_inr,blockAdj,dite_eq_left hi]
    apply Finset.mem_union_right
    have he : potentialEdge hi=potentialEdge (Ne.symm hi) :=
      Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))
    rw [he]
    exact starTo_mem (Ne.symm hi) hxy
  · change k∈X at hxy
    have hk:k≠j := fun he=>hj (he ▸ hxy)
    rw [swapFun_inr,swapFun_inl_ne _ _ _ _ hk,blockAdj,dite_eq_left (Ne.symm hk)]
    exact Finset.mem_union_right _ (starTo_mem (Ne.symm hk) hxy)
  · exact False.elim hxy

theorem blockValue_move (f : GraphProperty (Vtx A R)) (emb:R↪A)
    (H : Finset E) (X : Finset (Fin 5)) (j : Fin 5) (hj:j∉X) :
    blockValue f ∅ H X ≤ blockValue f ∅ (H∪starTo X j) (neighbors H j) := by
  have hsubset : potentialEdgeEquiv (swapPerm j emb) '' blockEdges ∅ H X ⊆
      blockEdges (R:=R) ∅ (H∪starTo X j) (neighbors H j) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,y,hxy,rfl⟩:=exists_edge_endpoints z
    rw [potentialEdgeEquiv_potentialEdge]
    exact block_move_adj j emb H X hj x y hz
  have h := f.mono hsubset
  rw [f.invariant] at h
  exact h


def blockSet (j : Fin 5) : Set (Vtx A R) := Set.range (fun a : A => Sum.inl (j,a))
def largeSet : Set (Vtx A R) := Set.range Sum.inl
def restSet : Set (Vtx A R) := Set.range Sum.inr

theorem blockSet_ncard [Fintype A] (j : Fin 5) :
    (blockSet (A:=A) (R:=R) j).ncard=Fintype.card A := by
  rw [blockSet,Set.ncard_range_of_injective (fun _ _ h=>congrArg Prod.snd (Sum.inl.inj h)),Nat.card_eq_fintype_card]
theorem largeSet_ncard [Fintype A] :
    (largeSet (A:=A) (R:=R)).ncard=5*Fintype.card A := by
  rw [largeSet,Set.ncard_range_of_injective Sum.inl_injective,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin]
theorem restSet_ncard [Fintype R] :
    (restSet (A:=A) (R:=R)).ncard=Fintype.card R := by
  rw [restSet,Set.ncard_range_of_injective Sum.inr_injective,Nat.card_eq_fintype_card]
theorem blockSet_compl_ncard [Fintype A] [Fintype R] (j : Fin 5) :
    (blockSet (A:=A) (R:=R) j)ᶜ.ncard=4*Fintype.card A+Fintype.card R := by
  rw [Set.ncard_compl,blockSet_ncard,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

theorem blockEdges_unmarked_subset (H : Finset E) :
    blockEdges (R:=R) (∅:Set A) H ∅ ⊆ Three.clique largeSet := by
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := exists_edge_endpoints e
  rw [Three.clique_pair]
  rcases x with ⟨i,a⟩|r <;> rcases y with ⟨j,b⟩|s
  · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · exact False.elim (Finset.notMem_empty _ he)
  · exact False.elim (Finset.notMem_empty _ he)
  · exact False.elim he

theorem blockEdges_fullmarked_contains (H : Finset E) :
    Three.cross (restSet (A:=A) (R:=R)) restSetᶜ ⊆ blockEdges ∅ H Finset.univ := by
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := exists_edge_endpoints e
  rw [Three.cross_pair] at he
  rcases x with ⟨i,a⟩|r <;> rcases y with ⟨j,b⟩|s
  · rcases he with ⟨⟨_,h⟩,_⟩|⟨⟨_,h⟩,_⟩ <;> cases h
  · exact Finset.mem_univ i
  · exact Finset.mem_univ j
  · rcases he with ⟨_,h⟩|⟨_,h⟩ <;> exact False.elim (h ⟨_,rfl⟩)

theorem block_no_adj_isolated (H : Finset E) (X : Finset (Fin 5)) (j : Fin 5)
    (hj : j∉X) (hn : neighbors H j=∅)
    {x : Vtx A R} (hx : x∈blockSet j) (y : Vtx A R) :
    ¬blockAdj ∅ H X x y := by
  obtain ⟨a,rfl⟩ := hx
  rcases y with ⟨i,b⟩|r
  · by_cases he : j≠i
    · rw [blockAdj,dite_eq_left he]
      intro h
      have h' := (neighbor_mem he).mpr h
      rw [hn] at h'
      exact Finset.notMem_empty _ h'
    · rw [blockAdj,dite_eq_right he]
      simp
  · exact hj

theorem blockEdges_isolated_subset (H : Finset E) (X : Finset (Fin 5)) (j : Fin 5)
    (hj : j∉X) (hn : neighbors H j=∅) :
    blockEdges (R:=R) (∅ : Set A) H X ⊆ Three.clique (blockSet j)ᶜ := by
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := exists_edge_endpoints e
  rw [Three.clique_pair]
  refine ⟨fun hx => block_no_adj_isolated H X j hj hn hx y he,?_⟩
  intro hy
  exact block_no_adj_isolated H X j hj hn hy x ((blockAdj_symm ∅ H X).symm x y he)

theorem block_adj_universal (H : Finset E) (X : Finset (Fin 5)) (j : Fin 5)
    (hj : j∈X) (hn : neighbors H j=Finset.univ.erase j)
    {x y : Vtx A R} (hx:x∈blockSet j) (hy:y∉blockSet j) :
    blockAdj ∅ H X x y := by
  obtain ⟨a,rfl⟩ := hx
  rcases y with ⟨i,b⟩|r
  · have h : j≠i := by
      intro h
      subst i
      exact hy ⟨b,rfl⟩
    rw [blockAdj,dite_eq_left h]
    apply (neighbor_mem h).mp
    rw [hn]
    exact Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩
  · exact hj

theorem blockEdges_universal_contains (H : Finset E) (X : Finset (Fin 5)) (j : Fin 5)
    (hj : j∈X) (hn : neighbors H j=Finset.univ.erase j) :
    Three.cross (blockSet (A:=A) (R:=R) j) (blockSet j)ᶜ ⊆ blockEdges ∅ H X := by
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := exists_edge_endpoints e
  rw [Three.cross_pair] at he
  rcases he with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact block_adj_universal H X j hj hn hx hy
  · exact (blockAdj_symm ∅ H X).symm y x (block_adj_universal H X j hj hn hy hx)


def blockFamily (f : GraphProperty (Vtx A R)) (S : Set A) (X : Finset (Fin 5)) :
    Set (Finset E) := {H | blockValue f S H X = false}

theorem blockFamily_lower (f : GraphProperty (Vtx A R)) (S : Set A) (X : Finset (Fin 5)) :
    IsLowerSet (blockFamily f S X) := by
  intro H H' hh hH
  change blockValue f S H X=false at hH
  change blockValue f S H' X=false
  have h := f.mono (blockEdges_mono (R:=R) (S:=S) (S':=S) (X:=X) (X':=X)
    (subset_refl _) hh (subset_refl _))
  change blockValue f S H' X ≤ blockValue f S H X at h
  rw [hH] at h
  cases he:blockValue f S H' X
  · rfl
  · rw [he] at h
    exact False.elim ((by decide : ¬true≤false) h)

open Classical in
theorem block_modDisk {f : GraphProperty (Vtx A R)} {d : ℕ}
    (hf : DecidesWithin f d) [Fintype A] [Fintype R]
    (hd : d<10*(Fintype.card A)^2) {p t : ℕ} [Fact p.Prime]
    (hA : Fintype.card A = p^t)
    (S : Set A) (X : Finset (Fin 5)) (hX : blockValue f S ∅ X=false) :
    Cech.IsModCohomologyDisk p (familyComplex (blockFamily f S X)
      (blockFamily_lower f S X)).vertexComplex.Realization ∅ 0 := by
  let U := freeEdges A R
  let : Fintype U := Fintype.ofFinite _
  let : Nonempty U := ⟨edgeAtFree 0 0 0⟩
  let F := blockEdges (R:=R) S ∅ X
  let K := {J : Finset U | restrictedValue f U F J=false}
  have hLOW := restriction_lower f U F
  have hE := block_restricted_value f S X ∅
  rw [orbitUnion_empty,Finset.map_empty,hX] at hE
  have hne : K.Nonempty := ⟨∅, hE⟩
  have hnev : ¬IsEvasiveFamily K :=
    (restricted_decidedWithin f hf U F).not_isEvasiveProblem (by rw [Nat.card_eq_fintype_card,free_card]; exact hd)
  have hinv : ∀ g : Trans A, ∀ J∈K, J.map ⟨(g•·),MulAction.injective g⟩∈K := by
    intro g J hJ
    change restrictedValue f U F _=false
    rw [restricted_translation_invariant]
    exact hJ
  let : Smith.IsInvariant (origK K hLOW) (Trans A) := isInvariant_familyComplex hLOW hinv
  let q : U→E := edgeEquiv ∘ freeLabel
  have hq : Function.Surjective q := edgeEquiv.surjective.comp freeLabel_surj
  have horb : ∀ x y, q x=q y ↔ ∃ g : Trans A,g•x=y := by
    intro x y
    change edgeEquiv (freeLabel x)=edgeEquiv (freeLabel y) ↔ _
    rw [edgeEquiv.apply_eq_iff_eq,freeLabel_orbits]
  have h := orbit_modDisk K hLOW q hq horb hne hnev (trans_isPGroup hA)
  have heq : orbitFamily K q=blockFamily f S X := by
    ext H
    change restrictedValue f U F (orbitUnion q H : Finset U)=false ↔ blockValue f S H X=false
    let T := H.map edgeEquiv.symm.toEmbedding
    have hT : T.map edgeEquiv.toEmbedding=H := by ext y; simp [T]
    have eq : orbitUnion q H=orbitUnion freeLabel T := by
      ext x
      simp [q,T,mem_orbitUnion]
    rw [eq]
    change restrictedValue f (freeEdges A R) (blockEdges S ∅ X) (orbitUnion freeLabel T : Finset U)=false ↔ _
    rw [block_restricted_value,hT]
  have heqK : reducedK K hLOW q = familyComplex (blockFamily f S X) (blockFamily_lower f S X) := by
    unfold reducedK
    congr 1
  rw [heqK] at h
  exact h

end Translate

end Blocks





end TopComb.Evasive.FourFifths

/-- info: 'TopComb.Evasive.FourFifths.Blocks.edgeAt_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.edgeAt_inj

/-- info: 'TopComb.Evasive.FourFifths.Blocks.free_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.free_card

/-- info: 'TopComb.Evasive.FourFifths.Blocks.freeLabel_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.freeLabel_orbits

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockEdges_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockEdges_restrict

/-- info: 'TopComb.Evasive.FourFifths.Blocks.restricted_translation_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.restricted_translation_invariant

/-- info: 'TopComb.Evasive.FourFifths.Blocks.trans_isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.trans_isPGroup

/-- info: 'TopComb.Evasive.FourFifths.Blocks.block_hZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.block_hZero

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockValue_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockValue_invariant

/-- info: 'TopComb.Evasive.FourFifths.Blocks.swapFun_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.swapFun_involutive

/-- info: 'TopComb.Evasive.FourFifths.Blocks.block_move_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.block_move_adj

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockValue_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockValue_move

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockSet_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockSet_ncard

/-- info: 'TopComb.Evasive.FourFifths.Blocks.largeSet_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.largeSet_ncard

/-- info: 'TopComb.Evasive.FourFifths.Blocks.restSet_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.restSet_ncard

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockSet_compl_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockSet_compl_ncard

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockEdges_unmarked_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockEdges_unmarked_subset

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockEdges_fullmarked_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockEdges_fullmarked_contains

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockEdges_isolated_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockEdges_isolated_subset

/-- info: 'TopComb.Evasive.FourFifths.Blocks.blockEdges_universal_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.blockEdges_universal_contains

/-- info: 'TopComb.Evasive.FourFifths.Blocks.block_modDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.block_modDisk
