module

public import TopComb.MonomialIdeals.Chordal

/-!
# Cycles through a connected set

In the proof of Lemma 14 of arXiv:0810.0311, a chordless path on three vertices outside
the closed neighborhood of a connected set cannot extend on both sides into its boundary.
A shortest walk through the set would close the extended path to a chordless cycle on at
least six vertices.
-/

@[expose] public section

open Finset Relation
open TopComb.MonomialIdeals

namespace TopComb.FlagObstructions

variable {V : Type} {G : SimpleGraph V} {A X : Finset V} {a b x y z : V}

/-- All induced cycles on `A` are triangles or pentagons, as in Theorem 1 of
arXiv:0810.0311. -/
def Allowed (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ n, 4 ≤ n → ∀ f : SimpleGraph.cycleGraph n ↪g G, (∀ i, f i ∈ A) → n = 5

theorem Allowed.mono {B : Finset V} (h : Allowed G A) (hb : B ⊆ A) :
    Allowed G B := fun n hn f hf => h n hn f fun i => hb (hf i)

theorem Allowed.cycle (h : Allowed G A) {n : ℕ} (hn : 4 ≤ n)
    (g : ℕ → V) (hg : ∀ i < n, g i ∈ A)
    (hc : ∀ i j, i < j → j < n →
      g i ≠ g j ∧ (G.Adj (g i) (g j) ↔ i + 1 = j ∨ i = 0 ∧ j + 1 = n)) : n = 5 := by
  have hinj : Function.Injective (fun i : Fin n => g i) := by
    intro i j hij
    exact Fin.ext (le_antisymm (le_of_not_gt fun e => (hc j i e i.isLt).1 hij.symm)
      (le_of_not_gt fun e => (hc i j e j.isLt).1 hij))
  refine h n hn ⟨⟨_,hinj⟩,?_⟩ (fun i => hg i i.isLt)
  intro i j
  change G.Adj (g i) (g j) ↔ _
  rw [cycleGraph_adj_iff_val (by omega)]
  rcases lt_trichotomy i.val j.val with he|he|he
  · rw [(hc i j he j.isLt).2]
    omega
  · rw [he]
    simp only [G.irrefl,false_iff]
    omega
  · rw [G.adj_comm,(hc j i he i.isLt).2]
    omega

/-- Two vertices that are different and nonadjacent. -/
def Apart (G : SimpleGraph V) (x y : V) : Prop := x ≠ y ∧ ¬ G.Adj x y

theorem Apart.symm (h : Apart G x y) : Apart G y x := ⟨h.1.symm,fun e => h.2 e.symm⟩

/-- Three consecutive vertices of an induced path. -/
structure Triple (G : SimpleGraph V) (x y z : V) : Prop where
  left : G.Adj x y
  right : G.Adj y z
  far : Apart G x z

theorem Triple.rev (t : Triple G x y z) : Triple G z y x :=
  ⟨t.right.symm,t.left.symm,t.far.symm⟩

/-- A chordless extension `a, x, y, z, b` of the triple `x, y, z`. -/
structure Extends (G : SimpleGraph V) (x y z a b : V) : Prop where
  ax : G.Adj a x
  ay : Apart G a y
  az : Apart G a z
  bz : G.Adj b z
  by' : Apart G b y
  bx : Apart G b x
  ab : Apart G a b

theorem Extends.rev (t : Extends G x y z a b) : Extends G z y x b a :=
  ⟨t.bz,t.by',t.bx,t.ax,t.ay,t.az,t.ab.symm⟩

/-- Every two vertices in the set are joined inside it. -/
def Joined (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ReflTransGen (fun i j => G.Adj i j ∧ i ∈ X ∧ j ∈ X) u v

open scoped Classical in
/-- The part of the graph outside the closed neighborhood of `X`. -/
noncomputable def outside (G : SimpleGraph V) (A X : Finset V) : Finset V :=
  {u ∈ A | ∀ v ∈ X, Apart G u v}

theorem mem_outside : x ∈ outside G A X ↔ x ∈ A ∧ ∀ v ∈ X, Apart G x v :=
  by classical exact mem_filter

private theorem shortest (hc : Joined G X) (ha : ∃ u ∈ X, G.Adj a u)
    (hb : ∃ v ∈ X, G.Adj b v) (hab : Apart G a b) :
    ∃ f : ℕ → V, ∃ m : ℕ, 2 ≤ m ∧ f 0 = a ∧ f m = b ∧
      (∀ i, 0 < i → i < m → f i ∈ X) ∧
      ∀ i j, i < j → j ≤ m → f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ i+1 = j) := by
  classical
  let r (u v : V) := G.Adj u v ∧ (u = a ∨ u ∈ X) ∧ (v = b ∨ v ∈ X)
  let P (n : ℕ) := ∃ f, IsWalkFromTo r (· = a) (· = b) f n
  have ex : ∃ n, P n := by
    obtain ⟨u,hu,ha⟩ := ha
    obtain ⟨v,hv,hb⟩ := hb
    have h : ReflTransGen r u v := ReflTransGen.mono
      (fun i j h => ⟨h.1,.inr h.2.1,.inr h.2.2⟩) _ _ (hc u hu v hv)
    obtain ⟨f,n,hf⟩ := exists_isWalkFromTo (r := r) (A := (· = a)) (B := (· = b))
      rfl rfl ((h.head ⟨ha,.inl rfl,.inr hu⟩).tail ⟨hb.symm,.inr hv,.inl rfl⟩)
    exact ⟨n,f,hf⟩
  let m := Nat.find ex
  obtain ⟨f,hf⟩ : P m := Nat.find_spec ex
  have h0 : f 0 = a := hf.1
  have h1 : f m = b := hf.2.1
  have hpath (i j) (hi : i < j) (hj : j ≤ m) :
      f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ i+1 = j) := by
    have h : ¬ (f i = f j ∨ r (f i) (f j) ∧ i+1 < j) := by
      intro e
      obtain ⟨g,n,hn,hg⟩ := hf.exists_shorter hi hj e
      exact Nat.find_min ex hn ⟨g,hg⟩
    refine ⟨fun e => h (.inl e),fun e => ?_,?_⟩
    · by_contra he
      have hv : f j = b ∨ f j ∈ X := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
          (hf.2.2 (j-1) (by omega)).2.2
      exact h (.inr ⟨⟨e,(hf.2.2 i (by omega)).2.1,hv⟩,by omega⟩)
    · rintro rfl
      exact (hf.2.2 i (by omega)).1
  have hm : 2 ≤ m := by
    by_contra hn
    rcases show m = 0 ∨ m = 1 by omega with e|e
    · exact hab.1 (h0.symm.trans (e ▸ h1 : f 0 = b))
    · exact hab.2 (by simpa [h0,show f 1 = b by rwa [← e]] using (hf.2.2 0 (by omega)).1)
  refine ⟨f,m,hm,h0,h1,?_,hpath⟩
  intro i hi hj
  exact (hf.2.2 i hj).2.1.resolve_left fun e => (hpath 0 i hi hj.le).1 (h0.trans e.symm)

private theorem endpoints {n : ℕ} (hn : 2 ≤ n) {f : ℕ → V} (ha : f 0 = a) (hb : f n = b)
    (hi : ∀ i, 0 < i → i < n → f i ∈ X)
    (h : ∀ v ∈ X, Apart G x v)
    (hax : a ≠ x) (hbx : b ≠ x) (i : ℕ) (hx : i ≤ n) :
    f i ≠ x ∧ (G.Adj (f i) x ↔ i = 0 ∧ G.Adj a x ∨ i = n ∧ G.Adj b x) := by
  by_cases he : i = 0
  · subst i
    rw [ha]
    exact ⟨hax,fun e => .inl ⟨rfl,e⟩,fun e => e.elim And.right (fun h => by omega)⟩
  by_cases he' : i = n
  · subst i
    simp [hb,hbx,(by omega : n ≠ 0)]
  exact ⟨(h _ (hi i (by omega) (by omega))).symm.1,by
    simp [he,he',(h _ (hi i (by omega) (by omega))).symm.2]⟩

/-- An induced extension whose ends touch the connected set closes to a forbidden cycle. -/
theorem Allowed.no_extension (h : Allowed G A) (hc : Joined G X) (hX : X ⊆ A)
    (hx : x ∈ outside G A X) (hy : y ∈ outside G A X) (hz : z ∈ outside G A X)
    (ht : Triple G x y z) (ha : a ∈ A) (hb : b ∈ A)
    (left : ∃ u ∈ X, G.Adj a u) (right : ∃ v ∈ X, G.Adj b v)
    (e : Extends G x y z a b) : False := by
  obtain ⟨f,n,hn,h0,h1,hi,hp⟩ := shortest hc left right e.ab
  obtain ⟨hx,hx'⟩ := mem_outside.mp hx
  obtain ⟨hy,hy'⟩ := mem_outside.mp hy
  obtain ⟨hz,hz'⟩ := mem_outside.mp hz
  let g (i : ℕ) := if i ≤ n then f i else if i = n+1 then z else if i = n+2 then y else x
  have hg (i) (h' : i < n+4) : g i ∈ A := by
    unfold g
    split_ifs with hs
    · by_cases hi' : i = 0
      · simpa [hi',h0] using ha
      by_cases hi'' : i = n
      · simpa [hi'',h1] using hb
      exact hX (hi i (by omega) (by omega))
    · exact hz
    · exact hy
    · exact hx
  have hm := h.cycle (by omega : 4 ≤ n+4) g hg
  refine (show n+4 ≠ 5 by omega) (hm ?_)
  intro i j hij hj
  unfold g
  by_cases hj' : j ≤ n
  · rw [ite_eq_left (by omega : i ≤ n), ite_eq_left hj',(hp i j hij hj').2]
    exact ⟨(hp i j hij hj').1,by omega⟩
  rw [ite_eq_right hj']
  by_cases hi' : i ≤ n
  · rw [ite_eq_left hi']
    split_ifs with hj1 hj2
    · obtain ⟨h₁,h₂⟩ := endpoints hn h0 h1 hi hz' e.az.1 e.bz.ne i hi'
      rw [h₂]
      simp only [e.az.2,e.bz,and_false,and_true,false_or]
      exact ⟨h₁,by omega⟩
    · obtain ⟨h₁,h₂⟩ := endpoints hn h0 h1 hi hy' e.ay.1 e.by'.1 i hi'
      rw [h₂]
      simp only [e.ay.2,e.by'.2,and_false,or_self]
      exact ⟨h₁,by simp only [false_iff]; omega⟩
    · obtain ⟨h₁,h₂⟩ := endpoints hn h0 h1 hi hx' e.ax.ne e.bx.1 i hi'
      rw [h₂]
      simp only [e.ax,e.bx.2,and_true,and_false,or_false]
      exact ⟨h₁,by omega⟩
  rw [ite_eq_right hi']
  split_ifs <;> first
    | omega
    | exact ⟨ht.right.ne',by simp only [ht.right.symm,true_iff]; omega⟩
    | exact ⟨ht.far.symm.1,by simp only [ht.far.symm.2,false_iff]; omega⟩
    | exact ⟨ht.left.ne',by simp only [ht.left.symm,true_iff]; omega⟩

end TopComb.FlagObstructions
