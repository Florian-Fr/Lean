module

public import TopologicalFLM.ClosureProof
public import TopologicalFLM.GeneratedRestriction

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Table
variable {F C : Type} [Field F]

variable {A : Table F} {o : Ops F C} {D r : ℕ}

def Table.Unital (A : Table F) :=
  (∀ d (x : A.M d),A.mul d 0 d A.one x = x) ∧ (∀ d (x : A.M d),A.mul d d 0 x A.one = x)
theorem Table.Part.degreeZeroAux {k d} {x : A.M d} (h : A.Part r k d x) (hd : d=0) :
    ∃ t : F,(hd ▸ x : A.M 0) = t • A.one := by
  induction h with
  | unit => exact ⟨1,by simp⟩
  | low h _ => omega
  | zero => subst_vars;exact ⟨0,by simp⟩
  | add _ _ i j =>
    subst_vars
    obtain ⟨s,hs⟩ := i rfl;obtain ⟨t,ht⟩ := j rfl
    exact ⟨s+t,by simp [hs,ht,add_smul]⟩
  | smul t _ i =>
    subst_vars
    obtain ⟨s,hs⟩ := i rfl
    exact ⟨t*s,by simp [hs,mul_smul]⟩
  | mul _ h _ _ _ _ => omega

theorem Table.Part.closed (hu : A.Unital) {a b d} (e : a+b=d) {x : A.M a} {y : A.M b}
    (hx : A.Part r 1 a x) (hy : A.Part r 1 b y) : A.Part r 1 d (A.mul d a b x y) := by
  by_cases h : a=0
  · subst a;rw [zero_add] at e;subst d
    obtain ⟨s,rfl⟩ := hx.degreeZeroAux rfl
    rw [map_smul,LinearMap.smul_apply,hu.1];exact .smul s hy
  by_cases h' : b=0
  · subst b;rw [add_zero] at e;subst d
    obtain ⟨s,rfl⟩ := hy.degreeZeroAux rfl
    rw [map_smul,hu.2];exact .smul s hx
  exact .mul le_rfl ⟨by omega,by omega,e⟩ hx hy

def Maximum (P : ℕ → Prop) (l) := (l ≠ 0 → P l) ∧ ∀ k,P k → k ≤ l
theorem maximum {P Q : ℕ → Prop} [DecidablePred Q] (bd : ∀ k,P k → k ≤ D)
    (iff' : ∀ k,0 < k → k ≤ D → (P k ↔ Q k)) : Maximum P (Nat.findGreatest Q D) := by
  refine ⟨fun h => (iff' _ (by omega) (Nat.findGreatest_le _)).mpr (Nat.findGreatest_of_ne_zero rfl h),?_⟩
  intro k hk
  by_contra! h
  exact Nat.findGreatest_is_greatest h (bd k hk) ((iff' k (by omega) (bd k hk)).mp hk)

namespace Reads
variable (w : Reads A o D)
include w in
theorem has (h : A.Truncates r D) {k} (hk : 0 < k) (hb : k ≤ D) :
    A.Nonvanishing r k ↔ Ops.Has (o.answer r D) k := by
  constructor
  · rintro ⟨d,hd,x,hx,he⟩
    have hl : d ≤ D := le_of_not_gt (fun e => he (h d e _ hx.first))
    refine ⟨d,List.mem_range.mpr (by omega),hd,?_⟩
    have hy : x ∈ sp w.v d (get (o.answer r D) k d) := (w.basis k d hk hb hl).1.symm ▸ (show x ∈ A.space r k d from hx)
    by_contra! he'
    have eq : get (o.answer r D) k d = [] := List.length_eq_zero_iff.mp (by omega)
    rw [eq] at hy
    have : vectors w.v d [] = ∅ := by ext;simp [vectors]
    simp [sp,this] at hy
    contradiction
  rintro ⟨d,hd,hd',he⟩
  obtain ⟨span,li⟩ := w.basis k d hk hb (show d ≤ D by simpa using hd)
  let i : Fin (get (o.answer r D) k d).length := ⟨0,he⟩
  have hy := w.mem d (get (o.answer r D) k d) _ (List.get_mem _ i)
  rw [span] at hy
  exact ⟨d,hd',_,hy,li.ne_zero i⟩

include w in
theorem cupLength (h : A.Truncates r D) :
    Maximum (A.Nonvanishing r) (Ops.lengthOut (o.answer r D)) :=
  maximum (fun _ hk => maxLength h hk) (fun _ hk hb => w.has h hk hb)

def TableCorrect (g : Grid C D) :=
  ∀ a b,a ≤ D → b ≤ D → ∀ x ∈ get g 1 a,∀ y ∈ get g 1 b,
    ∑ i : Fin (get g 1 (a+b)).length,o.entry g a b x y i • w.v (a+b) ((get g 1 (a+b)).get i) =
      A.mul (a+b) a b (w.v a x) (w.v b y)

theorem entries (hu : A.Unital) (hp : 1 ≤ D) (h : A.Truncates r D) :
    w.TableCorrect (o.answer r D) := by
  intro a b ha hb x hx y hy
  let g := o.answer r D
  have mem' (d) (hd : d ≤ D) (x) (hx : x ∈ get g 1 d) : A.Part r 1 d (w.v d x) :=
    w.sound _ _ _ le_rfl hp hd (w.mem _ _ _ hx)
  have ht := Part.closed hu rfl (mem' a ha x hx) (mem' b hb y hy)
  by_cases he : a+b ≤ D
  · rw [←w.multiply _ _ _ rfl he] at ht ⊢
    apply w.solve _ he
    rw [(w.basis 1 _ le_rfl hp he).1];exact ht
  rw [h _ (by omega) _ ht]
  have : IsEmpty (Fin (get (o.answer r D) 1 (a+b)).length) := by simp [get,he]
  simp
end Reads
end TopologicalFLM.Algorithms
