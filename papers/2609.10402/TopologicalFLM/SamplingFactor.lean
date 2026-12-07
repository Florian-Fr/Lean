module

public import TopologicalFLM.SampleBarrier
public import TopologicalFLM.OrdinaryMorse

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Sampling
open TauCeti Topology
open scoped Classical


open Factorization ContinuousMap
open scoped ContDiff
universe u
structure FiniteModel (d : ℕ) where
  space : Type u
  [top : TopologicalSpace space]
  [t2 : T2Space space]
  set : Set space
  [cw : CWComplex set]
  [fin : RelCWComplex.Finite set]
  dim : ∀ n,d < n → IsEmpty (RelCWComplex.cell set n)
attribute [instance] FiniteModel.top FiniteModel.t2 FiniteModel.cw FiniteModel.fin

variable {J : Type u} [Fintype J]
def zeros (n : ℕ) (b : Kernel J) := {p ∈ simplex J | avg p n b = 0}
def region (n : ℕ) (b : Kernel J) (ε : ℝ) := {p ∈ simplex J | avg p n b < ε}
def inclusion (n : ℕ) (b : Kernel J) {ε : ℝ} (hε : 0 < ε) : C(zeros n b,region n b ε) :=
  ⟨fun p => ⟨p.1,p.2.1,p.2.2.trans_lt hε⟩,by fun_prop⟩
def bound (n : ℕ) (ε : ℝ) (N : ℕ) : ℝ := 2*n*((n : ℝ)-1)/ε^2*Real.log N^2
def dim (n : ℕ) (ε : ℝ) (N : ℕ) := ⌊bound n ε N⌋₊
theorem bound_nonneg {n} (hn : 1 ≤ n) (ε N) : 0 ≤ bound n ε N := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bound; positivity

namespace Data
variable [Nonempty J] (A : Data J)
theorem model {η : ℝ} (hη : 0 < η) (hn : 1 ≤ A.n) (hb : Unit A.b) (ha : 0 < A.a)
    {c e : ℝ} (he : c < e) :
    ∃ S : Set (domain J), {x : domain J | A.G η (decode x.val) ≤ c} ⊆ S ∧
      S ⊆ {x : domain J | A.G η (decode x.val) ≤ e} ∧
      Model S ⌊(A.n : ℝ)*(A.n-1)/2/A.a^2⌋₊ := by
  refine model_potential (domain J) (decode ⁻¹' simplex J) (compact_decode_preimage (compact_simplex J) (Set.Subset.rfl))
    (fun x hx => domain_prob ⟨x,hx⟩) _ (A.smooth_G η) he (A.compact_domain_sublevel η e hη) ?_
  intro l x hx
  let R := fun y => -A.ε/2 + l y
  have h (v) : 0 ≤ hessianQuadraticForm R x v := by
    rw [hessianQuadraticForm_apply,(Jet.affine (-A.ε/2) l (x := x) (v := v)).second]
  have hd := index_bound A.n hn A.b hb A.a η ha hη.le R x (by unfold R;fun_prop) h hx
  have eq : (fun y => (A.G η ∘ decode) y + l y) = (fun y => potential A.n A.b A.a η (decode y) + R y) := by
    funext y; unfold G R Function.comp;ring
  rw [eq]
  exact Nat.le_floor ((le_div_iff₀ (sq_pos_of_pos ha)).mpr (by rwa [mul_comm]))

theorem factor (hn : 1 ≤ A.n) (hb : Unit A.b) (ha : 0 < A.a) (hε : 0 < A.ε)
    (hsize : A.a*Real.log (Fintype.card J) ≤ A.ε/2) :
    ∃ (Z : FiniteModel.{u} ⌊(A.n : ℝ)*(A.n-1)/2/A.a^2⌋₊) (f : C(zeros A.n A.b,Z.set)) (g : C(Z.set,region A.n A.b A.ε)),
      (g.comp f).Homotopic (inclusion A.n A.b hε) := by
  let X := zeros A.n A.b
  let Y := region A.n A.b A.ε
  have hX : IsCompact X := (compact_simplex J).inter_right (isClosed_eq (smooth A.n A.b).continuous continuous_const)
  obtain ⟨t,η,c,ht,ht',hη,hc,hh,hu⟩ := A.uniform_inward X hX (fun _ h => h.1) (fun _ h => A.sep ha.le hε h.1 h.2)
  obtain ⟨e,he,he'⟩ := exists_between hc
  obtain ⟨S,hS,hS',W,_,_,_,hfin,⟨E⟩,hd⟩ := A.model hη hn hb ha he
  let Z : FiniteModel ⌊(A.n : ℝ)*(A.n-1)/2/A.a^2⌋₊ := { space := W,set := Set.univ,dim := hd }
  let w := fun p : X => inward t p.val
  have hw (p : X) := inward_mem p.2.1 ht ht'
  have hdec (p : X) : decode (center (w p)) = w p := decode_center (hw p).1.2
  have hdom (p : X) : center (w p) ∈ domain J := by
    change ∀ j,0 < decode (center (w p)) j; rw [hdec];exact (hw p).2
  have hsmall (p : X) : (⟨center (w p),hdom p⟩ : domain J) ∈ S := by
    apply hS; change A.G η (decode (center (w p))) ≤ c; rw [hdec]; exact (hu _ p.2).le
  have ci : Continuous (fun z : ℝ × (J → ℝ) => inward z.1 z.2) := by unfold inward; apply continuous_pi;intro j;fun_prop
  have cw : Continuous w := ci.comp (continuous_const.prodMk continuous_subtype_val)
  let u : C(X,S) := ⟨fun p => ⟨⟨center (w p),hdom p⟩,hsmall p⟩,((continuous_center.comp cw).subtype_mk _).subtype_mk _⟩
  let v : C(S,Y) := ⟨fun x => ⟨decode x.val.val,domain_prob x.val,A.stays ha.le hsize (domain_prob x.val) hη.le ((hS' x.2).trans_lt he')⟩,
    ((smooth_decode (J := J)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let j : C(W,Z.set) := ⟨fun x => ⟨x,Set.mem_univ _⟩,continuous_id.subtype_mk _⟩
  let i : C(Z.set,W) := ⟨Subtype.val,continuous_subtype_val⟩
  have hhom : (inclusion A.n A.b hε).Homotopic (v.comp u) := by
    let F := fun z : unitInterval × X => inward (z.1.val*t) z.2.val
    have hf (z) : F z ∈ Y := by
      let s := z.1.val*t
      have hs : s ∈ Set.Icc 0 t := ⟨mul_nonneg z.1.property.1 ht.le, by dsimp [s];nlinarith [z.1.property.2]⟩
      have hprob : F z ∈ simplex J := by
        rcases hs.1.eq_or_lt with he|he
        · change inward s z.2.val ∈ simplex J;rw [←he,inward_zero]; exact z.2.2.1
        exact (inward_mem z.2.2.1 he (hs.2.trans_lt ht')).1
      exact ⟨hprob,A.stays ha.le hsize hprob le_rfl ((hh s hs _ z.2.2).trans hc)⟩
    have cf : Continuous F := ci.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
      (continuous_subtype_val.comp continuous_snd))
    refine ⟨⟨⟨fun z => ⟨F z,hf z⟩,cf.subtype_mk _⟩,fun p => Subtype.ext ?_,fun p => Subtype.ext ?_⟩⟩
    · change inward (0*t) _ = _; rw [zero_mul,inward_zero];rfl
    · change inward (1*t) _ = decode (center (w p));rw [one_mul,hdec]
  refine ⟨Z,(j.comp E.invFun).comp u,(v.comp E.toFun).comp i,?_⟩
  exact (((Homotopic.refl v).comp E.right_inv).comp (Homotopic.refl u)).trans hhom.symm
end Data

/-- Lemma 22 for the trivial group. The kernel can be ordered. Only its
values on lists of length n enter the sampling polynomial. -/
theorem sampling_factor (hN : 2 ≤ Fintype.card J) {n : ℕ} (hn : 1 ≤ n) {b : Kernel J} (hb : Unit b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : FiniteModel.{u} (dim n ε (Fintype.card J))) (f : C(zeros n b,Z.set)) (g : C(Z.set,region n b ε)),
      (g.comp f).Homotopic (inclusion n b hε) := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let L := Real.log (Fintype.card J)
  have hl : 0 < L := Real.log_pos (by exact_mod_cast hN)
  let a := ε/(2*L)
  let A : Data J := ⟨n,b,a,ε⟩
  have eq : dim n ε (Fintype.card J) = ⌊(A.n : ℝ)*(A.n-1)/2/A.a^2⌋₊ := by
    unfold dim bound
    change ⌊2*(n : ℝ)*(n-1)/ε^2*L^2⌋₊ = ⌊(n : ℝ)*(n-1)/2/(ε/(2*L))^2⌋₊
    congr 1;field_simp
  rw [eq]
  exact A.factor hn hb (by change 0 < ε/(2*L);positivity) hε (by change ε/(2*L)*L ≤ ε/2;field_simp;exact le_rfl)
end TopologicalFLM.Sampling
