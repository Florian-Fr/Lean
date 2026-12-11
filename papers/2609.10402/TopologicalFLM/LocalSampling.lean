module

public import TopologicalFLM.LocalVariance
public import TopologicalFLM.LocalMorse
public import TopologicalFLM.SamplingFactor

@[expose] public section
noncomputable section
namespace TopologicalFLM.Sampling
open TopComb TopComb.Sampling
open TauCeti Topology Finset
open scoped Classical


open Factorization ContinuousMap
open scoped ContDiff
universe u
variable {J : Type u} [Fintype J]
def localBound (n : ℕ) (ε : ℝ) (N : ℕ) := bound n ε N*varianceBudget ε
theorem tune (n N : ℕ) (hn : 1 ≤ n) (hN : 2 ≤ N) (ε : ℝ) (hε : 0 < ε) :
    ∃ x δ : ℝ, 0 < x ∧ 0 < δ ∧ x*Real.log N+δ/2 ≤ ε ∧
    ⌊localBound n ε N⌋₊ = ⌊2*(n : ℝ)*(n-1)*varianceBudget ε/x^2⌋₊ := by
  open Filter in
  let L := Real.log N
  have hl : 0 < L := Real.log_pos (by exact_mod_cast hN)
  let a := ε/L
  let c := 2*(n : ℝ)*(n-1)*varianceBudget ε
  let F := fun x : ℝ => c/x^2
  have hc : 0 ≤ c := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have := budget_pos hε;unfold c;positivity
  have ha : 0 < a := div_pos hε hl
  have he : localBound n ε N = F a := by unfold F c a localBound bound L;field_simp
  rw [he]
  have hf : ContinuousAt F a := continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ ha.ne')
  have hh := hf.eventually_lt continuousAt_const (Nat.lt_floor_add_one (F a))
  obtain ⟨x,hxa,hx,hx'⟩ := ((show ∀ᶠ x in 𝓝[<] a,x < a from self_mem_nhdsWithin).and
    (((lt_mem_nhds ha).and hh).filter_mono nhdsWithin_le_nhds)).exists
  let δ := ε - x*L
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hl).mp hxa)
  have ht : F a ≤ F x := by unfold F;gcongr
  have heq : ⌊F a⌋₊ = ⌊F x⌋₊ := le_antisymm (Nat.floor_mono ht)
    (Nat.lt_succ_iff.mp ((Nat.floor_lt (by unfold F;positivity)).mpr (by simpa using hx')))
  exact ⟨x,2*δ,hx,by positivity,by change x*L+2*δ/2 ≤ ε;unfold δ;linarith,heq⟩

namespace Data
variable [Nonempty J] (A : Data J)
theorem local_stays {δ : ℝ} (ha : 0 ≤ A.a) (hc : A.a * Real.log (Fintype.card J) + A.ε/2 ≤ δ)
    {p : J → ℝ} (hp : p ∈ simplex J) {η} (hη : 0 ≤ η) (h : A.G η p < 0) : avg p A.n A.b < δ := by
  have hl : ∑ j, Real.log (p j) ≤ 0 := sum_nonpos fun j _ => Real.log_nonpos (hp.1 j) (coord_le_one hp j)
  unfold G potential at h
  linarith [mul_nonpos_of_nonneg_of_nonpos hη hl,mul_le_mul_of_nonneg_left (entropy_bounds hp).1 ha]

variable {δ : ℝ}
theorem local_model {η : ℝ} (hη : 0 < η) (hn : 1 ≤ A.n) (hb : Unit A.b) (ha : 0 < A.a)
    (hδ : 0 < δ) (hsize : A.a*Real.log (Fintype.card J) + A.ε/2 ≤ δ) {c e : ℝ} (he : c < e) (he' : e < 0) :
    ∃ S : Set (domain J), {x : domain J | A.G η (decode x.val) ≤ c} ⊆ S ∧
      S ⊆ {x : domain J | A.G η (decode x.val) ≤ e} ∧
      Model S ⌊2*(A.n : ℝ)*(A.n-1)*varianceBudget δ/A.a^2⌋₊ := by
  refine local_model_potential (domain J) (decode ⁻¹' simplex J) (compact_decode_preimage (compact_simplex J) (Set.Subset.rfl))
    (fun x hx => domain_prob ⟨x,hx⟩) _ (A.smooth_G η) he (A.compact_domain_sublevel η e hη) ?_
  intro l x hx hxe
  let R := fun y => -A.ε/2 + l y
  have h (v) : 0 ≤ hessianQuadraticForm R x v := by
    rw [hessianQuadraticForm_apply,(Jet.affine (-A.ε/2) l (x := x) (v := v)).second]
  have hd := local_index A.n hn A.b hb A.a η ha hη.le R x (by unfold R;fun_prop) h hx hδ
    (A.local_stays ha.le hsize (domain_prob ⟨x,hx⟩) hη.le (hxe.trans_lt he')).le
  have eq : (fun y => (A.G η ∘ decode) y + l y) = (fun y => potential A.n A.b A.a η (decode y) + R y) := by
    funext y; unfold G R Function.comp;ring
  rw [eq]
  exact Nat.le_floor ((le_div_iff₀ (sq_pos_of_pos ha)).mpr (by rwa [mul_comm]))

theorem local_factor (hn : 1 ≤ A.n) (hb : Unit A.b) (ha : 0 < A.a) (hε : 0 < A.ε)
    (hδ : 0 < δ) (hsize : A.a*Real.log (Fintype.card J)+A.ε/2 ≤ δ) :
    ∃ (Z : FiniteModel.{u} ⌊2*(A.n : ℝ)*(A.n-1)*varianceBudget δ/A.a^2⌋₊) (f : C(zeros A.n A.b,Z.set)) (g : C(Z.set,region A.n A.b δ)),
      (g.comp f).Homotopic (inclusion A.n A.b hδ) := by
  let X := zeros A.n A.b
  let Y := region A.n A.b δ
  have hX : IsCompact X := (compact_simplex J).inter_right (isClosed_eq (smooth A.n A.b).continuous continuous_const)
  obtain ⟨t,η,c,ht,ht',hη,hc,hh,hu⟩ := A.uniform_inward X hX (fun _ h => h.1) (fun _ h => A.sep ha.le hε h.1 h.2)
  obtain ⟨e,he,he'⟩ := exists_between hc
  obtain ⟨S,hS,hS',W,_,_,_,hfin,⟨E⟩,hd⟩ := A.local_model hη hn hb ha hδ hsize he he'
  let Z : FiniteModel ⌊2*(A.n : ℝ)*(A.n-1)*varianceBudget δ/A.a^2⌋₊ := { space := W,set := Set.univ,dim := hd }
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
  let v : C(S,Y) := ⟨fun x => ⟨decode x.val.val,domain_prob x.val,A.local_stays ha.le hsize (domain_prob x.val) hη.le ((hS' x.2).trans_lt he')⟩,
    ((smooth_decode (J := J)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let j : C(W,Z.set) := ⟨fun x => ⟨x,Set.mem_univ _⟩,continuous_id.subtype_mk _⟩
  let i : C(Z.set,W) := ⟨Subtype.val,continuous_subtype_val⟩
  have hhom : (inclusion A.n A.b hδ).Homotopic (v.comp u) := by
    let F := fun z : unitInterval × X => inward (z.1.val*t) z.2.val
    have hf (z) : F z ∈ Y := by
      let s := z.1.val*t
      have hs : s ∈ Set.Icc 0 t := ⟨mul_nonneg z.1.property.1 ht.le, by dsimp [s];nlinarith [z.1.property.2]⟩
      have hprob : F z ∈ simplex J := by
        rcases hs.1.eq_or_lt with he|he
        · change inward s z.2.val ∈ simplex J;rw [←he,inward_zero]; exact z.2.2.1
        exact (inward_mem z.2.2.1 he (hs.2.trans_lt ht')).1
      exact ⟨hprob,A.local_stays ha.le hsize hprob le_rfl ((hh s hs _ z.2.2).trans hc)⟩
    have cf : Continuous F := ci.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
      (continuous_subtype_val.comp continuous_snd))
    refine ⟨⟨⟨fun z => ⟨F z,hf z⟩,cf.subtype_mk _⟩,fun p => Subtype.ext ?_,fun p => Subtype.ext ?_⟩⟩
    · change inward (0*t) _ = _; rw [zero_mul,inward_zero];rfl
    · change inward (1*t) _ = decode (center (w p));rw [one_mul,hdec]
  refine ⟨Z,(j.comp E.invFun).comp u,(v.comp E.toFun).comp i,?_⟩
  exact (((Homotopic.refl v).comp E.right_inv).comp (Homotopic.refl u)).trans hhom.symm
end Data

theorem local_sampling (hN : 2 ≤ Fintype.card J) {n : ℕ} (hn : 1 ≤ n) {b : Kernel J} (hb : Unit b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : FiniteModel.{u} ⌊localBound n ε (Fintype.card J)⌋₊) (f : C(zeros n b,Z.set)) (g : C(Z.set,region n b ε)),
      (g.comp f).Homotopic (inclusion n b hε) := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x,d,hx,hd,hsize,he⟩ := tune n _ hn hN ε hε
  let A : Data J := ⟨n,b,x,d⟩
  rw [he]
  exact A.local_factor hn hb hx hd hε hsize
end TopologicalFLM.Sampling
