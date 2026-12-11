module

public import TopologicalFLM.TapeLists
public import TopologicalFLM.WordExpansion
public import TopologicalFLM.AlgorithmBudget

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open TapeMachine.Bound Function
abbrev Raw := Facets Label
abbrev Input (A) := A × Raw
abbrev State (A) := A × ℕ × List (Job Label)
abbrev Packet (A) := A × ℕ × Raw
def scale (L D : ℕ) := (L+1)^(D+5)
theorem scale_rate (C L k : ℕ) (hL : 2 ≤ L) :
    (scale L (depth C L):ℝ)^k ≤ Real.exp (((32*C+40)*k)*Real.log (L:ℝ)^3) := by
  let t := Real.log (L:ℝ)
  let d := depth C L
  have h : (2:ℝ) ≤ L := by exact_mod_cast hL
  have ht : 1/2 ≤ t := by have := Real.log_le_log (by norm_num) h; linarith [Real.log_two_gt_d9]
  have hd : (d:ℝ)+5 ≤ (16*C+20)*t^2 := by have := (depth_bounds C L hL).2; nlinarith
  have hb : (scale L d:ℝ) ≤ Real.exp ((32*C+40)*t^3) := calc
    _ ≤ ((L:ℝ)+1)^(d+5) := by simp [scale]
    _ ≤ ((L:ℝ)^2)^(d+5) := by gcongr;nlinarith
    _ = Real.exp (((d:ℝ)+5)*(2*t)) := by
      rw [show (d:ℝ)+5=(↑(d+5):ℝ) by push_cast;rfl,Real.exp_nat_mul,show (2:ℝ)*t=t+t by ring,
        Real.exp_add,show Real.exp t = (L:ℝ) from Real.exp_log (by linarith),pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ t by linarith)])
  rw [show (32*(C:ℝ)+40)*k*Real.log (L:ℝ)^3 = k*((32*C+40)*t^3) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hb k

variable {A B : Type} [Wire A] [Wire B]
def rate (c k L : ℕ) := Real.exp (((32*(c:ℝ)+40)*k)*Real.log (L:ℝ)^3)
def Quasi (c : ℕ) (g : A → B) := ∃ (p : Prog) (k : ℕ),Computes p g ∧
  ∀ x : A,2 ≤ size x → (cost p x:ℝ) ≤ rate c k (size x)
theorem start_poly : Poly (start (V := Label)) := ident.map (right.pair (fixed []))
theorem grow_poly : Poly (grow (V := Label)) := by
  have h : Poly (extend (V := Label)) := ident.cons (left.map (left.fst.pair (right.cons left.snd)))
  exact ident.flat (h.comp right)
def adv (s : State A) : State A := (s.1,s.2.1,grow s.2.2)
def init (c : ℕ) (x : Input A) : ℕ × State A :=
  let D := depth c (size x)
  (D+2,x.1,D,start x.2)
def ready (s : State A) : Packet A := (s.1,s.2.1,s.2.2.map Prod.snd)
def expansion (c : ℕ) (x : Input A) : Packet A :=
  let D := depth c (size x)
  (x.1,D,words x.2 D)
theorem adv_iter (c) (x : Input A) (n) :
    (adv^[n]) (init c x).2 = (x.1,depth c (size x),jobs x.2 n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih];simp [adv,jobs,iterate_succ_apply']
theorem init_poly (c) : Poly (init (A := A) c) := by
  have h : Poly (fun x : Input A => depth c (size x)) := (digit_poly c).comp measure
  exact h.inc.inc.pair (left.pair (h.pair (start_poly.comp right)))
theorem adv_poly : Poly (adv (A := A)) := left.pair (right.fst.pair (grow_poly.comp right.snd))
theorem ready_poly : Poly (ready (A := A)) := left.pair (right.fst.pair (right.snd.map right.snd))

theorem scale_large (L D : ℕ) (hl : 2 ≤ L) : L ≤ scale L D ∧ D+2 ≤ scale L D := by
  constructor
  · exact (Nat.le_succ L).trans (Nat.le_self_pow (by omega) _)
  exact (Nat.lt_two_pow_self (n := D+2)).le.trans (by unfold scale;gcongr <;> omega)
def spaceBound : Bound := 2*var+1+(2*var+1+var*(2*(2*var+1+var*(2*var+1))+1))
theorem state_size (c) (x : Input A) (h : 2 ≤ size x) (i : ℕ) (hi : i ≤ (init c x).1) :
    let W := scale (size x) (depth c (size x))
    size ((adv^[i]) (init c x).2) ≤ spaceBound W := by
  let L := size x
  let D := depth c L
  let W := scale L D
  change i ≤ D+2 at hi
  obtain ⟨hl,hd⟩ := scale_large L D h
  have hp : L*(L+1)^i ≤ W := calc
    _ ≤ (L+1)^(i+1) := by rw [pow_succ'];gcongr;omega
    _ ≤ _ := by unfold W scale; exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a,fs⟩ := x
  have hb : size fs ≤ L := by simp [L]
  have ha : size a ≤ W := (show size a ≤ L by simp [L];omega).trans hl
  have hiw : i ≤ W := hi.trans hd
  have he : D ≤ W := (Nat.le_add_right D 2).trans hd
  rw [adv_iter]
  change size (a,D,jobs fs i) ≤ spaceBound W
  rw [size_pair,size_pair,size_nat]
  change 2*size a+1+(2*D+1+size (jobs fs i)) ≤ 2*W+1+(2*W+1+W*(2*(2*W+1+W*(2*W+1))+1))
  have hj := jobs_size fs L i hb
  have hfw : size (jobs fs i) ≤ W*(2*(2*W+1+W*(2*W+1))+1) := Nat.le_trans hj (Nat.mul_le_mul hp (by gcongr))
  omega
/-- A uniform binary program for *any* polynomial computation on the
explicit skeleton, with polynomial overhead in the expanded size. -/
theorem expansion_quasi (c : ℕ) (g : Packet A → B) (hg : Poly g) : Quasi c (fun x => g (expansion c x)) := by
  obtain ⟨p,t,h,ht⟩ := phases (init_poly c) adv_poly (hg.comp ready_poly)
  obtain ⟨k,hk⟩ := (t.comp spaceBound).power
  refine ⟨p,k,?_,?_⟩
  · intro x
    have hh := h x
    dsimp only at hh
    rw [adv_iter] at hh
    exact hh
  intro x hx
  let L := size x
  let D := depth c L
  let W := scale L D
  obtain ⟨hl,hd⟩ := scale_large L D hx
  have hb : W ≤ spaceBound W := by simp [spaceBound];omega
  have htime := ht x (spaceBound W) (hl.trans hb) (hd.trans hb) (state_size c x hx)
  specialize hk W (hx.trans hl)
  rw [comp_at] at hk
  exact (show (cost p x:ℝ) ≤ (W:ℝ)^k by exact_mod_cast htime.trans hk).trans (scale_rate c L k hx)

variable {V : Type} [DecidableEq V] (K : AbstractSimplicialComplex V)
/-- Explicit face list, permitting repetitions, arbitrary order and
empty words (ignored). Every listed bit label is transported by e. -/
def Lists (e : V → Label) (ls : Raw) := ∃ ws : Facets V,labeled e ws=ls ∧ ∀ a,a ∈ faces ws ↔ a ∈ K
theorem lists_words (e : V → Label) (fs : Facets V) (hp : Presents K fs) (D : ℕ) :
    Lists (K.skeleton (D+1)) e (words (labeled e fs) D) :=
  ⟨words fs D,(named_words e fs D).symm,by rw [faces_words];exact expand_spec K fs hp D⟩
theorem input_bounds [Fintype V] (e : V → Label) (fs : Facets V) (hp : Presents K fs) (a : A) :
    Fintype.card V ≤ size (a,labeled e fs) ∧ fs.length ≤ size (a,labeled e fs) := by
  obtain ⟨h₁,h₂⟩ := bound_input K e fs hp
  rw [size_pair];omega
end TopologicalFLM.Algorithms.TapeMachine
