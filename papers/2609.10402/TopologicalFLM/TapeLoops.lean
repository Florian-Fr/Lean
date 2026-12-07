module

public import TopologicalFLM.TapeBounds

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TapeMachine.Bound
variable {A B C E : Type} [Wire A] [Wire B] [Wire C] [Wire E]

open Function
variable {p : Prog} {f : A → A}
theorem repeat_out (h : Computes p f) (x) (n) :
    (repeatBits (run p) (enc n) (enc x)).out = enc ((f^[n]) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (repeatBits (run p) (enc n) (run p (enc x)).out).out = _
    rw [h x,ih,iterate_succ_apply]
theorem repeat_cost (h : Computes p f) {t : Bound} (ht : ∀ x : A,cost p x ≤ t (size x))
    (n M : ℕ) (x : A) (hM : ∀ i ≤ n,size ((f^[i]) x) ≤ M) :
    (repeatBits (run p) (enc n) (enc x)).time ≤ (n+1)*(32*(1+M)+t M) := by
  induction n generalizing x with
  | zero =>
    have hx : size x ≤ M := hM 0 le_rfl
    change 16*(1+size x+size x) ≤ _;omega
  | succ n ih =>
    have hx : size x ≤ M := hM 0 (by omega)
    have hu := (ht x).trans (t.mono hx)
    have hy : ∀ i ≤ n,size ((f^[i]) (f x)) ≤ M := fun i hi => hM (i+1) (by omega)
    have hv := ih (f x) hy
    have hw := hy n le_rfl
    change (repeatBits (run p) (false::enc n) (enc x)).time ≤ _
    rw [repeatBits,h x,repeat_out h,Nat.succ_mul]
    simp only [cost,size] at hx hu hw
    simp only [tick];omega
theorem loop (hf : Poly f) : ∃ (p : Prog) (t : Bound),
    Computes p (fun x : ℕ × A => (f^[x.1]) x.2) ∧
    ∀ (n M : ℕ) (x : A),n ≤ M → (∀ i ≤ n,size ((f^[i]) x) ≤ M) → cost p (n,x) ≤ t M := by
  obtain ⟨p,t,h,ht⟩ := hf
  refine ⟨.loop p,128*(1+var)+(var+1)*(32*(1+var)+t),?_,?_⟩
  · rintro ⟨n,x⟩;simp [run,tick,repeat_out h]
  intro n M x hn hm
  have hu := (repeat_cost h ht n M x hm).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))
  have hx : size x ≤ M := hm 0 (Nat.zero_le n)
  have hy := hm n le_rfl
  have hz : (enc n).length = n := size_nat _
  simp only [size] at hx hy
  simp [cost,run,tick,repeat_out h,hz];omega

theorem iter {g : B → A} {l : B → ℕ} (hf : Poly f) (hg : Poly g) (hn : Poly l)
    (u : Bound) (hu : ∀ b i,i ≤ l b → size ((f^[i]) (g b)) ≤ u (size b)) :
    Poly (fun b => (f^[l b]) (g b)) := by
  obtain ⟨p,t,h,hb⟩ := hn.pair hg
  obtain ⟨q,r,j,hc⟩ := loop hf
  refine ⟨.seq p q,32*(1+var+t+r.comp (t+u)),seq_comp h j,fun b => (seq_cost h b).trans ?_⟩
  have h₁ := hb b
  have h₂ := (h.sized b).trans h₁
  simp only [size_pair,size_nat] at h₂
  have h₃ := hc (l b) (t (size b)+u (size b)) (g b) (by omega) (fun i hi => (hu b i hi).trans (by omega))
  simp;omega

theorem visit_nil (p e) : visit (run p) e [] = tick e [] := by rw [visit];rfl
theorem visit_cons (p e a s) : visit (run p) e (pack a s) =
    tick (pack e (pack a s)) ((run p (pack e a)).out ++ (visit (run p) e s).out)
      ((run p (pack e a)).time+(visit (run p) e s).time) := by
  have hn : pack a s ≠ [] := by cases a <;> simp [pack]
  rw [visit,dite_eq_right hn,split_pack]

theorem visit_out {f : E × A → List B} (h : Computes p f) (e : E) (s : List A) :
    (visit (run p) (enc e) (enc s)).out = enc (s.flatMap fun x => f (e,x)) := by
  induction s with
  | nil => simp [visit_nil,tick]
  | cons x xs ih =>
    have hh := h (e,x);rw [enc_pair] at hh
    simp [visit_cons,hh,tick,ih]

theorem visit_cost {t : Bound} (ht : ∀ x : E × A,cost p x ≤ t (size x)) (e : E) (s : List A)
    (M : ℕ) (hM : size (e,s) ≤ M) :
    let z := visit (run p) (enc e) (enc s)
    z.out.length ≤ s.length*t M ∧ z.time ≤ (s.length+1)*(16*(1+M+M*t M)+t M) := by
  induction s with
  | nil =>
    simp only [size_pair,size_nil] at hM;unfold size at hM
    simp [visit_nil,tick];omega
  | cons x xs ih =>
    have hr : size (e,xs) ≤ M := by simp at hM ⊢;omega
    obtain ⟨a,b⟩ := ih hr
    have hlen : (xs.length+1) ≤ M := (length_le (x::xs)).trans (by rw [size_pair] at hM;omega)
    have hc := (ht (e,x)).trans (t.mono (show size (e,x) ≤ M by simp at hM ⊢;omega))
    have hd := (out_bound p (enc (e,x))).trans hc
    have he := Nat.mul_le_mul_right (t M) hlen
    rw [Nat.succ_mul] at he
    simp only [cost,enc_pair] at hc hd
    simp only [size,enc_pair,enc_cons] at hM
    simp only [enc_cons,visit_cons,tick,List.length_append,List.length_cons]
    constructor
    · rw [Nat.succ_mul xs.length];omega
    rw [Nat.succ_mul (xs.length+1)];omega

theorem each {f : E × A → List B} (hf : Poly f) :
    Poly (fun x : E × List A => x.2.flatMap fun a => f (x.1,a)) := by
  obtain ⟨p,t,h,ht⟩ := hf
  refine ⟨.each p,(var+2)*(16*(1+var+var*t)+t),?_,?_⟩
  · rintro ⟨e,s⟩;simp [run,tick,visit_out h]
  rintro ⟨e,s⟩
  let M := size (e,s)
  obtain ⟨a,b⟩ := visit_cost ht e s M le_rfl
  have hl : s.length ≤ M := (length_le s).trans (by simp [M])
  have a' := a.trans (Nat.mul_le_mul_right _ hl)
  have b' := b.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hl 1))
  simp only [cost,run,tick,enc_pair,split_pack]
  change 16*(1+M+_) + _ ≤ (M+2)*(16*(1+M+M*t M)+t M)
  rw [Nat.succ_mul (M+1)];omega

theorem Poly.flat {f : E → List A} {g : E × A → List B} (hf : Poly f) (hg : Poly g) :
    Poly (fun e => (f e).flatMap fun a => g (e,a)) := (each hg).comp (ident.pair hf)
theorem Poly.map {f : E → List A} {g : E × A → B} (hf : Poly f) (hg : Poly g) :
    Poly (fun e => (f e).map fun a => g (e,a)) := (hf.flat hg.single).congr (by intro e;generalize f e = s;induction s <;> simp_all)
end TopologicalFLM.Algorithms.TapeMachine
