module

public import TopComb.PosetSorting.GapRankWord
public import TopComb.PosetSorting.GapSupports
public import TopComb.PosetSorting.GeneralizedCrossProduct
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A network for two gaps in a finite poset

Add a bottom and a top vertex, draw each strict order edge upward,
and draw three distinguished edges in the opposite direction. The
distinguished edges measure two internal gaps and the total span.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapPoset

variable {X : Type*}

abbrev Vertex (X : Type*) := Option (Option X)

def bot : Vertex X := none
def top : Vertex X := some none
def old (a : X) : Vertex X := some (some a)

def upward (r : X → X → Prop) (a b : Vertex X) : Prop :=
  (a = bot ∧ b ≠ bot) ∨ (a ≠ top ∧ b = top) ∨
    ∃ i j : X, r i j ∧ i ≠ j ∧ a = old i ∧ b = old j

abbrev Edge (r : X → X → Prop) :=
  Fin 3 ⊕ {ab : Vertex X × Vertex X // upward r ab.1 ab.2}

variable (r : X → X → Prop) (x y z : X)

def model : GapModel (Vertex X) (Edge r) where
  G := {
    src := Sum.elim (fun i => if i = 0 then old y else if i = 1 then old z else top)
      fun e => e.1.1
    dst := Sum.elim (fun i => if i = 0 then old x else if i = 1 then old y else bot)
      fun e => e.1.2 }
  o := bot
  t := top
  x := old x
  y := old y
  z := old z
  a := .inl 0
  b := .inl 1
  c := .inl 2
  ab := by simp
  ac := by simp
  bc := by simp
  sa := rfl
  da := rfl
  sb := rfl
  db := rfl
  sc := rfl
  dc := rfl

theorem card_vertex (X : Type*) [Fintype X] : Fintype.card (Vertex X) = Fintype.card X + 2 := by
  simp [Vertex]

private theorem outside {e : Edge r} (he : e ∉ (model r x y z).B) :
    upward r ((model r x y z).G.src e) ((model r x y z).G.dst e) := by
  rcases e with i|a
  · fin_cases i <;> simp [model,GapModel.B] at he
  · exact a.property

private theorem edge {a b : Vertex X} (h : upward r a b) :
    ∃ e ∉ (model r x y z).B,
      (model r x y z).G.src e = a ∧ (model r x y z).G.dst e = b :=
  ⟨.inr ⟨(a,b),h⟩,by simp [model,GapModel.B],rfl,rfl⟩

theorem bounds : (model r x y z).Bounds where
  bot _ hv := edge r x y z (.inl ⟨rfl,hv⟩)
  top _ hv := edge r x y z (.inr (.inl ⟨hv,rfl⟩))


theorem bounded : (model r x y z).G.Bounded := by
  let P := model r x y z
  intro p hp a b
  have h₀ : p P.t ≤ p P.o := sub_nonneg.mp (hp P.c)
  have hb (v : Vertex X) : p P.o ≤ p v := by
    by_cases h : v = P.o
    · rw [h]
    obtain ⟨e,_,h₁,h₂⟩ := (bounds r x y z).bot v h
    have he := sub_nonneg.mp (hp e)
    rwa [h₁,h₂] at he
  have ht (v : Vertex X) : p v ≤ p P.t := by
    by_cases h : v = P.t
    · rw [h]
    obtain ⟨e,_,h₁,h₂⟩ := (bounds r x y z).top v h
    have he := sub_nonneg.mp (hp e)
    rwa [h₁,h₂] at he
  exact le_antisymm ((ht a).trans (h₀.trans (hb b))) ((ht b).trans (h₀.trans (hb a)))

variable {r x y z}

/-- The three distinguished edges admit arbitrary prescribed differences. -/
theorem solve (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w : Edge r → ℝ) :
    ∃ p, ∀ e ∈ (model r x y z).B, w e + (model r x y z).G.grad p e = 0 := by
  let p : Vertex X → ℝ := fun v =>
    if v = top then w (.inl 2) else
    if v = old z then w (.inl 0) + w (.inl 1) else
    if v = old y then w (.inl 0) else 0
  refine ⟨p,?_⟩
  intro e he
  simp only [GapModel.B,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl <;>
    simp [Network.grad,model,p,old,top,bot,hxy,hxz,hyz]

private def tick (M a b c i : ℕ) : ℕ :=
  if i < a then i
  else if i < b then M + (i-a)
  else if i < c then 3*M + (i-b)
  else 5*M + (i-c)

private theorem tick_bounds {M a b c i : ℕ} (hi : 0 < i) (hi' : i < M) :
    0 < tick M a b c i ∧ tick M a b c i < 6*M := by
  unfold tick
  split_ifs <;> omega

private theorem tick_mono {M a b c i j : ℕ} (hj : j < M) (h : i < j) :
    tick M a b c i < tick M a b c j := by
  unfold tick
  split_ifs <;> omega


variable [Fintype X]

private theorem scale [IsPartialOrder X r] (hxy : r x y) (hyz : r y z)
    (hne : x ≠ y) (hne' : y ≠ z) :
    ∃ p : X → ℝ, (∀ i, 0 < p i ∧ p i < 3) ∧ (∀ i j, r i j → i ≠ j → p i < p j) ∧
      p y = p x + 1 ∧ p z = p y + 1 := by
  obtain ⟨s,hs⟩ := linearExtensions_nonempty r
  obtain ⟨hlin,hsub⟩ := mem_linearExtensions.1 hs
  let M := Fintype.card X + 1
  let a := position s x
  let b := position s y
  let c := position s z
  let f (i : ℕ) := tick M a b c i
  have hab : a < b := position_add_one_le (hsub _ _ hxy) hne
  have hbc : b < c := position_add_one_le (hsub _ _ hyz) hne'
  have hb (i : X) : 0 < position s i ∧ position s i < M :=
    let h := mem_Icc.1 (position_mem_Icc (s := s) i)
    ⟨h.1,Nat.lt_succ_of_le h.2⟩
  have hm : 0 < (M : ℝ) := by unfold M; positivity
  have hm' : 0 < 2*(M : ℝ) := by positivity
  refine ⟨fun i => f (position s i) / (2 * (M : ℝ)),fun i => ?_,fun i j hij hne => ?_,?_⟩
  · have ⟨h₁,h₂⟩ := tick_bounds (a := a) (b := b) (c := c) (hb i).1 (hb i).2
    refine ⟨div_pos (Nat.cast_pos.mpr h₁) hm', (div_lt_iff₀ hm').mpr ?_⟩
    have h : (f (position s i) : ℝ) < 6 * M := by exact_mod_cast h₂
    linarith
  · exact (div_lt_div_iff_of_pos_right hm').mpr
      (Nat.cast_lt.mpr (tick_mono (hb j).2 (position_add_one_le (hsub _ _ hij) hne)))
  · have h₁ : f (position s x) = M := by change f a = M; simp [f,tick,hab]
    have h₂ : f (position s y) = 3*M := by change f b = _; simp [f,tick,hab.not_gt,hbc]
    have h₃ : f (position s z) = 5*M := by
      change f c = _
      simp [f,tick,(hab.trans hbc).not_gt,hbc.not_gt]
    simp only [h₁,h₂,h₃]
    push_cast
    constructor <;> field_simp <;> ring


/-- A strictly increasing potential realizes unit internal gaps and total
span three. -/
theorem strict [IsPartialOrder X r] (hxy : r x y) (hyz : r y z)
    (hne : x ≠ y) (hne' : y ≠ z) :
    (model r x y z).G.Strict (model r x y z).base (model r x y z).B := by
  let P := model r x y z
  obtain ⟨f,hf,hm,ha,hb⟩ := scale hxy hyz hne hne'
  let p : Vertex X → ℝ := fun v => v.elim 0 fun w => w.elim 3 f
  have hup (a b : Vertex X) (h : upward r a b) : p a < p b := by
    rcases h with ⟨rfl,hb⟩|⟨ha,rfl⟩|⟨i,j,hij,hne,rfl,rfl⟩
    · rcases b with _ | (_ | i)
      · exact (hb rfl).elim
      · exact (by norm_num : (0:ℝ) < 3)
      · exact (hf i).1
    · rcases a with _ | (_ | i)
      · exact (by norm_num : (0:ℝ) < 3)
      · exact (ha rfl).elim
      · exact (hf i).2
    · exact hm i j hij hne
  refine ⟨p,fun e he => ?_,fun e he => ?_⟩
  · have hne : e ≠ P.c := by
      intro he'
      apply he
      rw [he']
      simp [P,GapModel.B]
    have h₀ : P.base e = 0 := by
      change e ∉ P.B at he
      simp [GapModel.base,hne,he]
    change 0 < P.base e + P.G.grad p e
    rw [h₀,zero_add,Network.grad,sub_pos]
    exact hup _ _ (outside r x y z he)
  · simp only [GapModel.B,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl <;>
      simp [GapModel.base,GapModel.B,Network.grad,model,p,old,bot,top,ha,hb]


variable {s : X → X → Prop} {k l u : ℕ}

private theorem encode (hc : k+l+u+4 = Fintype.card (Vertex X))
    (hs : s ∈ linearExtensions r)
    (h₁ : (position s y : ℤ) - position s x = k+1)
    (h₂ : (position s z : ℤ) - position s y = l+1) :
    ∃ R ∈ (model r x y z).words (model r x y z).B k l u,
      ∀ i, (R (old i)).val = position s i := by
  obtain ⟨hlin,hsub⟩ := mem_linearExtensions.mp hs
  have hc' := card_vertex X
  have hm (i : X) := mem_Icc.mp (position_mem_Icc (s := s) i)
  let f : Vertex X → ℕ := fun v => v.elim 0 fun w => w.elim (k+l+u+3) (position s)
  have hf (v : Vertex X) : f v < k+l+u+4 := by
    rcases v with _ | (_ | a)
    · exact Nat.zero_lt_succ _
    · exact Nat.lt_succ_self _
    · change position s a < _
      have := hm a
      omega
  let R : Vertex X → Fin (k+l+u+4) := fun v => ⟨f v,hf v⟩
  have hi : Injective R := by
    intro a b hab
    have he : f a = f b := congrArg Fin.val hab
    rcases a with _|(_|a) <;> rcases b with _|(_|b) <;>
      simp [f] at he ⊢
    all_goals first
      | exact position_injective s he
      | (have := hm a; omega)
      | (have := hm b; omega)
  have hmono (a b : Vertex X) (h : upward r a b) : R a ≤ R b := by
    change f a ≤ f b
    rcases h with ⟨rfl,_⟩|⟨_,rfl⟩|⟨i,j,hij,hne,rfl,rfl⟩
    · exact Nat.zero_le _
    · exact Nat.le_of_lt_succ (hf _)
    · exact Nat.le_of_succ_le (position_add_one_le (hsub _ _ hij) hne)
  refine ⟨R, ?_,fun i => rfl⟩
  simp only [GapModel.words, mem_filter_univ]
  refine ⟨((Fintype.bijective_iff_injective_and_card R).mpr
    ⟨hi,by rw [Fintype.card_fin,hc]⟩).2,rfl,rfl,?_,?_,
    fun e he => hmono _ _ (outside r x y z he),?_⟩
  · change position s y = position s x + (k+1)
    omega
  · change position s z = position s y + (l+1)
    omega
  · simp


private theorem decode (hc : k+l+u+4 = Fintype.card (Vertex X))
    {R : Vertex X → Fin (k+l+u+4)}
    (hR : R ∈ (model r x y z).words (model r x y z).B k l u) :
    ∃ s ∈ linearExtensions r, (position s y : ℤ) - position s x = k+1 ∧
      (position s z : ℤ) - position s y = l+1 ∧ ∀ i, (R (old i)).val = position s i := by
  simp only [GapModel.words,mem_filter_univ] at hR
  obtain ⟨hs,h₀,ht,h₁,h₂,hm,_⟩ := hR
  change (R bot).val = 0 at h₀
  change (R top).val = k+l+u+3 at ht
  change (R (old y)).val = (R (old x)).val + (k+1) at h₁
  change (R (old z)).val = (R (old y)).val + (l+1) at h₂
  have hi := ((Fintype.bijective_iff_surjective_and_card R).mpr
    ⟨hs,by rw [Fintype.card_fin,hc]⟩).1
  have hc' := card_vertex X
  have hr (i : X) : 1 ≤ (R (old i)).val ∧ (R (old i)).val ≤ Fintype.card X := by
    have hne : (R (old i)).val ≠ (R bot).val :=
      fun h => (by simp [bot,old] : old i ≠ bot) (hi (Fin.ext h))
    have hne' : (R (old i)).val ≠ (R top).val :=
      fun h => (by simp [top,old] : old i ≠ top) (hi (Fin.ext h))
    omega
  let f : X → Fin (Fintype.card X) := fun i =>
    ⟨(R (old i)).val - 1,by have := hr i; omega⟩
  have hinj : Injective f := by
    intro i j hij
    have hi' := hr i
    have hj' := hr j
    have he : (R (old i)).val - 1 = (R (old j)).val - 1 := congrArg Fin.val hij
    have he' : old i = old j := hi (Fin.ext (by omega))
    simpa [old] using he'
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj,(Fintype.card_fin _).symm⟩)
  have hp (i) : (R (old i)).val = position (ofEquiv e) i := by
    rw [position_ofEquiv]
    exact (Nat.sub_add_cancel (hr i).1).symm
  refine ⟨ofEquiv e,mem_linearExtensions.mpr ⟨inferInstance,?_⟩,?_,?_,hp⟩
  · intro i j hij
    by_cases he : i = j
    · subst j
      exact le_rfl
    obtain ⟨a,ha,ha₁,ha₂⟩ := edge r x y z (.inr (.inr ⟨i,j,hij,he,rfl,rfl⟩))
    have hle := hm a ha
    rw [ha₁,ha₂] at hle
    exact Nat.sub_le_sub_right hle 1
  · rw [← hp,← hp]
    omega
  · rw [← hp,← hp]
    omega


/-- At the maximal number of ranks, the surjective words are in bijection
with linear extensions having the given two gaps. -/
theorem card_words (r : X → X → Prop) (x y z : X) (k l u : ℕ)
    (hc : k+l+u+4 = Fintype.card (Vertex X)) :
    ((model r x y z).words (model r x y z).B k l u).card =
      signedGapCount r x y z (k+1) (l+1) := by
  let S := {s ∈ linearExtensions r | (position s y : ℤ) - position s x = k+1 ∧
    (position s z : ℤ) - position s y = l+1}
  let P := model r x y z
  have hmap : ∀ s ∈ S, ∃ R ∈ P.words P.B k l u, ∀ i, (R (old i)).val = position s i := by
    intro s hs
    obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp hs
    exact encode hc hs h₁ h₂
  choose! f hf he using hmap
  change #(P.words P.B k l u) = #S
  symm
  refine card_bij (fun s _ => f s) hf ?_ ?_
  · intro s hs t ht h
    have := (mem_linearExtensions.mp (mem_filter.mp hs).1).1
    have := (mem_linearExtensions.mp (mem_filter.mp ht).1).1
    apply eq_of_position_eq
    intro i
    rw [← he s hs,← he t ht,h]
  · intro R hR
    obtain ⟨s,hs,h₁,h₂,hsR⟩ := decode hc hR
    have hS : s ∈ S := mem_filter.mpr ⟨hs,h₁,h₂⟩
    refine ⟨s,hS,?_⟩
    have hf' := hf s hS
    simp only [GapModel.words,mem_filter_univ] at hf' hR
    funext v
    apply Fin.ext
    rcases v with _|(_|i)
    · exact hf'.2.1.trans hR.2.1.symm
    · exact hf'.2.2.1.trans hR.2.2.1.symm
    · exact (he s hS i).trans (hsR i).symm

end TopComb.PosetSorting.GapPoset
