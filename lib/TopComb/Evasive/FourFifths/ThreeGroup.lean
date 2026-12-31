module

public import TopComb.Evasive.PrimePower
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set TopComb

namespace TopComb.Evasive.FourFifths.Three

abbrev Vert (C A B : Type) := C ⊕ (A ⊕ B)
def cSet (C A B : Type) : Set (Vert C A B) := Set.range Sum.inl
def aSet (C A B : Type) : Set (Vert C A B) := Set.range (Sum.inr ∘ Sum.inl)
def bSet (C A B : Type) : Set (Vert C A B) := Set.range (Sum.inr ∘ Sum.inr)

def clique {V : Type} (S : Set V) : Set (PotentialEdge V) := {e | ∀ x ∈ e.val, x ∈ S}
def cross {V : Type} (S T : Set V) : Set (PotentialEdge V) :=
  {e | ∃ x∈S, ∃ y∈T, e.val = s(x,y)}

theorem clique_pair {V : Type} (S : Set V) {x y : V} (h : x ≠ y) :
    potentialEdge h ∈ clique S ↔ x∈S ∧ y∈S := by
  simp only [clique,Set.mem_ofPred_eq,potentialEdge,Sym2.mem_iff]
  constructor
  · intro h; exact ⟨h x (Or.inl rfl),h y (Or.inr rfl)⟩
  · rintro ⟨hx,hy⟩ z (rfl|rfl) <;> assumption

theorem cross_pair {V : Type} (S T : Set V) {x y : V} (h : x ≠ y) :
    potentialEdge h ∈ cross S T ↔ (x∈S ∧ y∈T) ∨ (y∈S ∧ x∈T) := by
  simp only [cross,Set.mem_ofPred_eq,potentialEdge,Sym2.eq_iff]
  constructor
  · rintro ⟨u,hu,v,hv,hxy|hxy⟩ <;> rcases hxy with ⟨rfl,rfl⟩
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨hu,hv⟩
  · rintro (⟨hx,hy⟩|⟨hy,hx⟩)
    · exact ⟨x,hx,y,hy,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨y,hy,x,hx,Or.inr ⟨rfl,rfl⟩⟩

theorem edge_cases {V : Type} (e : PotentialEdge V) :
    ∃ x y : V, ∃ h : x≠y, e=potentialEdge h := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y => exact ⟨x,y,by simpa using he,rfl⟩

section Group
variable (C A B : Type) [Field C]

abbrev BigGroup := affinePerms C × (Equiv.Perm A × Equiv.Perm B)
abbrev SlopeGroup := Cˣ × (Equiv.Perm A × Equiv.Perm B)

def slopeAll : BigGroup C A B →* SlopeGroup C A B :=
  (affinePermsSlope C).prodMap (MonoidHom.id _)

variable {C A B}
variable (u : Cˣ) (τA : Equiv.Perm A) (τB : Equiv.Perm B)

def GSub : Subgroup (BigGroup C A B) :=
  (Subgroup.zpowers (u,τA,τB)).comap (slopeAll C A B)

abbrev G := GSub u τA τB

def slopeCyc : G u τA τB →* Subgroup.zpowers (u,τA,τB) :=
  ((slopeAll C A B).comp (GSub u τA τB).subtype).codRestrict _ (fun g => g.property)

abbrev Translation := (slopeCyc u τA τB).ker

theorem cyc_quot : IsCyclic (G u τA τB ⧸ Translation u τA τB) := by
  let e := QuotientGroup.quotientKerEquivRange (slopeCyc u τA τB)
  exact isCyclic_of_injective (e.toMonoidHom) e.injective

def affineProjection : Translation u τA τB →* (affinePermsSlope C).ker :=
  (((MonoidHom.fst (affinePerms C) _).comp (GSub u τA τB).subtype).comp
    (Translation u τA τB).subtype).codRestrict _ (fun g => by
      have h := congrArg Subtype.val (MonoidHom.mem_ker.mp g.property)
      exact MonoidHom.mem_ker.mpr (congrArg Prod.fst h))

theorem affineProjection_injective : Function.Injective (affineProjection u τA τB) := by
  intro g h eq
  have hg := congrArg Subtype.val (MonoidHom.mem_ker.mp g.property)
  have hh := congrArg Subtype.val (MonoidHom.mem_ker.mp h.property)
  have hg₂ : g.val.val.2=1 := congrArg Prod.snd hg
  have hh₂ : h.val.val.2=1 := congrArg Prod.snd hh
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val eq
  · rw [hg₂,hh₂]

theorem translation_pgroup {p t : ℕ} (hc : Nat.card C = p^t) :
    IsPGroup p (Translation u τA τB) :=
  IsPGroup.of_injective (isPGroup_ker_affinePermsSlope hc) _ (affineProjection_injective u τA τB)

def blockHom : BigGroup C A B →* Equiv.Perm (Vert C A B) :=
  (Equiv.Perm.sumCongrHom C (A⊕B)).comp
    ((affinePerms C).subtype.prodMap (Equiv.Perm.sumCongrHom A B))

def permHom : G u τA τB →* Equiv.Perm (Vert C A B) :=
  (blockHom (C:=C) (A:=A) (B:=B)).comp (GSub u τA τB).subtype

instance action : MulAction (G u τA τB) (Vert C A B) :=
  MulAction.compHom _ (permHom u τA τB)

@[simp] theorem smul_c (g : G u τA τB) (x:C) :
    g • (Sum.inl x : Vert C A B) = Sum.inl (g.val.1.val x) := rfl
@[simp] theorem smul_a (g : G u τA τB) (x:A) :
    g • (Sum.inr (Sum.inl x) : Vert C A B) = Sum.inr (Sum.inl (g.val.2.1 x)) := rfl
@[simp] theorem smul_b (g : G u τA τB) (x:B) :
    g • (Sum.inr (Sum.inr x) : Vert C A B) = Sum.inr (Sum.inr (g.val.2.2 x)) := rfl

def groupElt (i:ℤ) (b:C) : G u τA τB :=
  ⟨(affinePerm (↑(u^i) : C) (u^i).ne_zero b,τA^i,τB^i), by
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨i,?_⟩
    apply Prod.ext
    · apply Units.ext
      exact (affinePermsSlope_affinePerm _ _ _).symm
    · rfl⟩

theorem groupElt_c (i:ℤ) (b x:C) :
    groupElt u τA τB i b • (Sum.inl x : Vert C A B) =
      Sum.inl ((↑(u^i):C)*x+b) := rfl

theorem groupElt_a (i:ℤ) (b:C) (x:A) :
    groupElt u τA τB i b • (Sum.inr (Sum.inl x) : Vert C A B) = Sum.inr (Sum.inl ((τA^i) x)) := rfl
theorem groupElt_b (i:ℤ) (b:C) (x:B) :
    groupElt u τA τB i b • (Sum.inr (Sum.inr x) : Vert C A B) = Sum.inr (Sum.inr ((τB^i) x)) := rfl

theorem c_double_trans (hu : ∀ z:Cˣ, z∈Subgroup.zpowers u) {x y x' y':C}
    (hxy:x≠y) (hxy':x'≠y') :
    ∃ g:G u τA τB, g • (Sum.inl x : Vert C A B)=Sum.inl x' ∧
      g • (Sum.inl y : Vert C A B)=Sum.inl y' := by
  let w := Units.mk0 ((x'-y')/(x-y)) (div_ne_zero (sub_ne_zero.mpr hxy') (sub_ne_zero.mpr hxy))
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hu w)
  refine ⟨groupElt u τA τB i (x'-(↑(u^i):C)*x), ?_, ?_⟩
  · rw [groupElt_c]
    congr 1
    ring
  · rw [groupElt_c]
    congr 1
    rw [hi]
    change ((x'-y')/(x-y))*y+(x'-(x'-y')/(x-y)*x)=y'
    field_simp [sub_ne_zero.mpr hxy]
    ring

theorem ca_trans (hA : ∀ x y:A, ∃ i:ℤ,(τA^i) x=y) (x y:C) (a a':A) :
    ∃ g:G u τA τB, g • (Sum.inl x : Vert C A B)=Sum.inl y ∧
      g • (Sum.inr (Sum.inl a) : Vert C A B)=Sum.inr (Sum.inl a') := by
  obtain ⟨i,hi⟩ := hA a a'
  refine ⟨groupElt u τA τB i (y-(↑(u^i):C)*x), ?_, ?_⟩
  · rw [groupElt_c]; congr 1; ring
  · rw [groupElt_a,hi]

theorem cb_trans (hB : ∀ x y:B, ∃ i:ℤ,(τB^i) x=y) (x y:C) (b b':B) :
    ∃ g:G u τA τB, g • (Sum.inl x : Vert C A B)=Sum.inl y ∧
      g • (Sum.inr (Sum.inr b) : Vert C A B)=Sum.inr (Sum.inr b') := by
  obtain ⟨i,hi⟩ := hB b b'
  refine ⟨groupElt u τA τB i (y-(↑(u^i):C)*x), ?_, ?_⟩
  · rw [groupElt_c]; congr 1; ring
  · rw [groupElt_b,hi]

theorem exists_cycle (A:Type) [Finite A] :
    ∃ τ : Equiv.Perm A, ∀ x y:A, ∃ i:ℤ,(τ^i) x=y := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨τ,hτ,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  refine ⟨τ,?_⟩
  intro x y
  obtain ⟨n,_,hn⟩ := Equiv.Perm.IsCycleOn.exists_pow_eq hτ (Finset.mem_univ x) (Finset.mem_univ y)
  exact ⟨(n:ℤ),by simpa using hn⟩

end Group

section Codes
variable (C A B : Type)

abbrev FreeCode := PotentialEdge C ⊕ ((C×A) ⊕ (C×B))

def ccEdge (e : PotentialEdge C) : PotentialEdge (Vert C A B) :=
  ⟨Sym2.map Sum.inl e.val,fun h=>e.prop ((Sym2.isDiag_map Sum.inl_injective).mp h)⟩

def caEdge (x:C) (y:A) : PotentialEdge (Vert C A B) :=
  potentialEdge (x:=Sum.inl x) (y:=Sum.inr (Sum.inl y)) (by simp)
def cbEdge (x:C) (y:B) : PotentialEdge (Vert C A B) :=
  potentialEdge (x:=Sum.inl x) (y:=Sum.inr (Sum.inr y)) (by simp)

def encode : FreeCode C A B → PotentialEdge (Vert C A B)
  | .inl e => ccEdge C A B e
  | .inr (.inl z) => caEdge C A B z.1 z.2
  | .inr (.inr z) => cbEdge C A B z.1 z.2

theorem encode_injective : Function.Injective (encode C A B) := by
  intro e f h
  have he := congrArg Subtype.val h
  rcases e with e|⟨e|e⟩ <;> rcases f with f|⟨f|f⟩
  · obtain ⟨x,y,hxy,rfl⟩ := edge_cases e
    obtain ⟨z,w,hzw,rfl⟩ := edge_cases f
    simp only [encode,ccEdge,potentialEdge,Sym2.map_mk,Sym2.eq_iff,Sum.inl.injEq] at he
    apply congrArg Sum.inl
    apply Subtype.ext
    exact Sym2.eq_iff.mpr he
  · obtain ⟨x,y,hxy,rfl⟩ := edge_cases e
    simp [encode,ccEdge,caEdge,potentialEdge] at he
  · obtain ⟨x,y,hxy,rfl⟩ := edge_cases e
    simp [encode,ccEdge,cbEdge,potentialEdge] at he
  · obtain ⟨x,y,hxy,rfl⟩ := edge_cases f
    simp [encode,ccEdge,caEdge,potentialEdge] at he
  · simp [encode,caEdge,potentialEdge] at he
    exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext he.1 he.2)
  · simp [encode,caEdge,cbEdge,potentialEdge] at he
  · obtain ⟨x,y,hxy,rfl⟩ := edge_cases f
    simp [encode,ccEdge,cbEdge,potentialEdge] at he
  · simp [encode,caEdge,cbEdge,potentialEdge] at he
  · simp [encode,cbEdge,potentialEdge] at he
    exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext he.1 he.2)

def freeSet : Set (PotentialEdge (Vert C A B)) := Set.range (encode C A B)
def codeEquiv : FreeCode C A B ≃ freeSet C A B :=
  Equiv.ofInjective _ (encode_injective C A B)

theorem freeSet_eq : freeSet C A B =
    clique (cSet C A B) ∪ (cross (cSet C A B) (aSet C A B) ∪ cross (cSet C A B) (bSet C A B)) := by
  ext e
  obtain ⟨x,y,hxy,rfl⟩ := edge_cases e
  constructor
  · rintro ⟨z,hz⟩
    rcases z with z|⟨z|z⟩
    · obtain ⟨u,v,huv,rfl⟩ := edge_cases z
      have h := congrArg Subtype.val hz
      simp only [encode,ccEdge,potentialEdge,Sym2.map_mk,Sym2.eq_iff] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      all_goals exact Or.inl ((clique_pair _ _).mpr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)
    · have h := congrArg Subtype.val hz
      simp only [encode,caEdge,potentialEdge,Sym2.eq_iff] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ((cross_pair _ _ _).mpr (Or.inl ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)))
      · exact Or.inr (Or.inl ((cross_pair _ _ _).mpr (Or.inr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)))
    · have h := congrArg Subtype.val hz
      simp only [encode,cbEdge,potentialEdge,Sym2.eq_iff] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr (Or.inr ((cross_pair _ _ _).mpr (Or.inl ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)))
      · exact Or.inr (Or.inr ((cross_pair _ _ _).mpr (Or.inr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)))
  · rintro (hc|ha|hb)
    · obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := (clique_pair _ _).mp hc
      refine ⟨.inl (potentialEdge (fun h => hxy (congrArg Sum.inl h))),rfl⟩
    · obtain (⟨⟨u,rfl⟩,⟨v,rfl⟩⟩|⟨⟨u,rfl⟩,⟨v,rfl⟩⟩) := (cross_pair _ _ _).mp ha
      · exact ⟨.inr (.inl (u,v)),rfl⟩
      · exact ⟨.inr (.inl (u,v)),Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))⟩
    · obtain (⟨⟨u,rfl⟩,⟨v,rfl⟩⟩|⟨⟨u,rfl⟩,⟨v,rfl⟩⟩) := (cross_pair _ _ _).mp hb
      · exact ⟨.inr (.inr (u,v)),rfl⟩
      · exact ⟨.inr (.inr (u,v)),Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))⟩

theorem free_card [Finite C] [Finite A] [Finite B] :
    Nat.card (freeSet C A B) = (Nat.card C).choose 2 + Nat.card C*(Nat.card A+Nat.card B) := by
  rw [← Nat.card_congr (codeEquiv C A B),Nat.card_sum,Nat.card_sum,natCard_potentialEdge,Nat.card_prod,Nat.card_prod,Nat.mul_add]

def tag : FreeCode C A B → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def q : freeSet C A B → Fin 3 := tag C A B ∘ (codeEquiv C A B).symm

theorem tag_surj [Nontrivial C] [Nonempty A] [Nonempty B] :
    Function.Surjective (tag C A B) := by
  intro i
  fin_cases i
  · obtain ⟨x,y,hxy⟩ := exists_pair_ne C
    exact ⟨.inl (potentialEdge hxy),rfl⟩
  · exact ⟨.inr (.inl (Classical.choice inferInstance,Classical.choice inferInstance)),rfl⟩
  · exact ⟨.inr (.inr (Classical.choice inferInstance,Classical.choice inferInstance)),rfl⟩

theorem q_surj [Nontrivial C] [Nonempty A] [Nonempty B] :
    Function.Surjective (q C A B) :=
  (tag_surj C A B).comp (codeEquiv C A B).symm.surjective

end Codes

section Orbit
variable {C A B:Type} [Field C]
variable (u : Cˣ) (τA : Equiv.Perm A) (τB : Equiv.Perm B)

def smulCode (g : G u τA τB) : FreeCode C A B → FreeCode C A B
  | .inl e => .inl (potentialEdgeEquiv g.val.1.val e)
  | .inr (.inl (x,y)) => .inr (.inl (g.val.1.val x,g.val.2.1 y))
  | .inr (.inr (x,y)) => .inr (.inr (g.val.1.val x,g.val.2.2 y))

theorem smulCode_encode (g : G u τA τB) (e : FreeCode C A B) :
    encode C A B (smulCode u τA τB g e) = g • encode C A B e := by
  rcases e with e|⟨⟨x,y⟩|⟨x,y⟩⟩
  · obtain ⟨x,y,hxy,rfl⟩ := edge_cases e
    rfl
  · rfl
  · rfl

theorem free_smul_mem (g : G u τA τB) (e : freeSet C A B) :
    g • e.val ∈ freeSet C A B := by
  rcases e.prop with ⟨a,ha⟩
  exact ⟨smulCode u τA τB g a,(smulCode_encode u τA τB g a).trans (congrArg (g • ·) ha)⟩

instance freeAction : MulAction (G u τA τB) (freeSet C A B) where
  smul g e := ⟨g • e.val,free_smul_mem u τA τB g e⟩
  one_smul _e := Subtype.ext (one_smul _ _)
  mul_smul _g _h _e := Subtype.ext (mul_smul _ _ _)

theorem codeEquiv_smul (g : G u τA τB) (e : FreeCode C A B) :
    codeEquiv C A B (smulCode u τA τB g e) = g • codeEquiv C A B e :=
  Subtype.ext (smulCode_encode u τA τB g e)

theorem tag_smulCode (g : G u τA τB) (e : FreeCode C A B) :
    tag C A B (smulCode u τA τB g e) = tag C A B e := by
  rcases e with e|⟨e|e⟩ <;> rfl

theorem q_smul (g : G u τA τB) (e : freeSet C A B) :
    q C A B (g • e)=q C A B e := by
  obtain ⟨z,rfl⟩ := (codeEquiv C A B).surjective e
  rw [← codeEquiv_smul]
  simp [q,tag_smulCode]

theorem smulCode_trans
    (hu : ∀ z:Cˣ,z∈Subgroup.zpowers u)
    (hA : ∀ x y:A,∃ i:ℤ,(τA^i) x=y) (hB : ∀ x y:B,∃ i:ℤ,(τB^i) x=y)
    (e f : FreeCode C A B) (h : tag C A B e=tag C A B f) :
    ∃ g:G u τA τB,smulCode u τA τB g e=f := by
  rcases e with e|⟨e|e⟩ <;> rcases f with f|⟨f|f⟩ <;> simp [tag] at h
  · obtain ⟨x,y,hxy,rfl⟩ := edge_cases e
    obtain ⟨z,w,hzw,rfl⟩ := edge_cases f
    obtain ⟨g,h1,h2⟩ := c_double_trans u τA τB hu hxy hzw
    simp only [smul_c,Sum.inl.injEq] at h1 h2
    refine ⟨g,?_⟩
    change Sum.inl (potentialEdgeEquiv _ _) = _
    apply congrArg Sum.inl
    apply Subtype.ext
    change s(g.val.1.val x,g.val.1.val y)=s(z,w)
    rw [h1,h2]
  · obtain ⟨g,h1,h2⟩ := ca_trans u τA τB hA e.1 f.1 e.2 f.2
    simp only [smul_c,smul_a,Sum.inl.injEq,Sum.inr.injEq] at h1 h2
    refine ⟨g,?_⟩
    simp [smulCode,h1,h2]
  · obtain ⟨g,h1,h2⟩ := cb_trans u τA τB hB e.1 f.1 e.2 f.2
    simp only [smul_c,smul_b,Sum.inl.injEq,Sum.inr.injEq] at h1 h2
    refine ⟨g,?_⟩
    simp [smulCode,h1,h2]

theorem orbit_eq
    (hu : ∀ z:Cˣ,z∈Subgroup.zpowers u)
    (hA : ∀ x y:A,∃ i:ℤ,(τA^i) x=y) (hB : ∀ x y:B,∃ i:ℤ,(τB^i) x=y)
    (e f : freeSet C A B) :
    q C A B e=q C A B f ↔ ∃g:G u τA τB,g•e=f := by
  constructor
  · intro h
    obtain ⟨e,rfl⟩ := (codeEquiv C A B).surjective e
    obtain ⟨f,rfl⟩ := (codeEquiv C A B).surjective f
    simp only [q,Function.comp_apply,Equiv.symm_apply_apply] at h
    obtain ⟨g,hg⟩ := smulCode_trans u τA τB hu hA hB e f h
    exact ⟨g,(codeEquiv_smul u τA τB g e).symm.trans (congrArg (codeEquiv C A B) hg)⟩
  · rintro ⟨g,rfl⟩
    exact (q_smul u τA τB g e).symm

end Orbit
end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.clique_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.clique_pair

/-- info: 'TopComb.Evasive.FourFifths.Three.cross_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cross_pair

/-- info: 'TopComb.Evasive.FourFifths.Three.edge_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.edge_cases

/-- info: 'TopComb.Evasive.FourFifths.Three.cyc_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cyc_quot

/-- info: 'TopComb.Evasive.FourFifths.Three.affineProjection_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.affineProjection_injective

/-- info: 'TopComb.Evasive.FourFifths.Three.translation_pgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.translation_pgroup

/-- info: 'TopComb.Evasive.FourFifths.Three.c_double_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.c_double_trans

/-- info: 'TopComb.Evasive.FourFifths.Three.ca_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.ca_trans

/-- info: 'TopComb.Evasive.FourFifths.Three.cb_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cb_trans

/-- info: 'TopComb.Evasive.FourFifths.Three.exists_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.exists_cycle

/-- info: 'TopComb.Evasive.FourFifths.Three.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.encode_injective

/-- info: 'TopComb.Evasive.FourFifths.Three.freeSet_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.freeSet_eq

/-- info: 'TopComb.Evasive.FourFifths.Three.free_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.free_card

/-- info: 'TopComb.Evasive.FourFifths.Three.q_surj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.q_surj

/-- info: 'TopComb.Evasive.FourFifths.Three.smulCode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.smulCode_encode

/-- info: 'TopComb.Evasive.FourFifths.Three.free_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.free_smul_mem

/-- info: 'TopComb.Evasive.FourFifths.Three.q_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.q_smul

/-- info: 'TopComb.Evasive.FourFifths.Three.smulCode_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.smulCode_trans

/-- info: 'TopComb.Evasive.FourFifths.Three.orbit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.orbit_eq
