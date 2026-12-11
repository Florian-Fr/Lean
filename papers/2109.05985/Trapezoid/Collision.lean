module

public import Trapezoid.Defs

@[expose] public section

/-! # Collisions of the trapezoid test map -/

noncomputable section
namespace Trapezoid

private theorem sum_diff_injective {d : ℕ} {x y u v : E d}
    (hp : x+y = u+v) (hm : x-y = u-v) : x=u ∧ y=v := by
  have hp' (i : Fin d) : x i + y i = u i + v i := congrArg (fun z : E d => z i) hp
  have hm' (i : Fin d) : x i - y i = u i - v i := congrArg (fun z : E d => z i) hm
  constructor <;> ext i <;> linarith [hp' i,hm' i]

private theorem endpoints_ne {d : ℕ} (center : E d) {offset : E d} (h : offset ≠ 0) :
    center+offset ≠ center-offset := by
  intro eq
  apply h
  ext i
  have he : center i + offset i = center i - offset i := congrArg (fun z : E d => z i) eq
  change offset i = 0
  linarith

/-- Two proportional vectors with the same initial point give a collinear triple;
the second scalar may be negative if a chord was reversed. -/
private theorem collinear_of_chords_from {n : ℕ} {x y z : E n} {s t : ℝ}
    (hs : s ≠ 0) (h : s • (x-z) = t • (y-z)) : Collinear ℝ {x,y,z} := by
  rw [collinear_iff_of_mem (p₀ := z) (by simp)]
  refine ⟨y-z,?_⟩
  rintro p (hp | hp | hp)
  · rw [show p=x from hp]
    refine ⟨s⁻¹*t,?_⟩
    change x = (s⁻¹*t) • (y-z) + z
    apply sub_eq_iff_eq_add.mp
    have eq := congrArg (fun v : E n => s⁻¹ • v) h
    simpa only [smul_smul,inv_mul_cancel₀ hs,one_smul] using eq
  · rw [show p=y from hp]
    exact ⟨1,by simp⟩
  · rw [show p=z from hp]
    exact ⟨0,by simp⟩

/-- If two nontrivial directed chords are neither coincident nor reversed,
parallelism either gives four distinct vertices or a three-point collinearity. -/
private theorem classify_chords {d n : ℕ} (f : E d → E n) {a b c e : E d} {s t : ℝ}
    (hab : a ≠ b) (hce : c ≠ e) (same : ¬ (a=c ∧ b=e)) (rev : ¬ (a=e ∧ b=c))
    (hs : 0 < s) (ht : 0 < t) (eq : s • (f a-f b) = t • (f c-f e)) :
    InscribesTrapezoid f ∨ ThreeCollinear f := by
  by_cases hac : a=c
  · subst c
    have hbe : b ≠ e := fun h => same ⟨rfl,h⟩
    refine Or.inr ⟨b,e,a,by simp; grind,collinear_of_chords_from (t := t) hs.ne' ?_⟩
    simpa only [← smul_neg,neg_sub] using congrArg Neg.neg eq
  by_cases hae : a=e
  · subst e
    have hbc : b ≠ c := fun h => rev ⟨rfl,h⟩
    refine Or.inr ⟨b,c,a,by simp; grind,collinear_of_chords_from (t := -t) hs.ne' ?_⟩
    simpa only [neg_smul,← smul_neg,neg_sub] using congrArg Neg.neg eq
  by_cases hbc : b=c
  · subst c
    refine Or.inr ⟨a,e,b,by simp; grind,collinear_of_chords_from (t := -t) hs.ne' ?_⟩
    simpa only [neg_smul,← smul_neg,neg_sub] using eq
  by_cases hbe : b=e
  · subst e
    exact Or.inr ⟨a,c,b,by simp; grind,collinear_of_chords_from hs.ne' eq⟩
  exact Or.inl ⟨a,b,c,e,by simp; grind,s,t,hs,ht,eq⟩

/-- Lemma 5. A zero of the paper's test map yields an inscribed trapezoid or
a collinear triple. Only positivity of the two weights, injectivity of `f`,
and a zero-preserving injective slice of the auxiliary operator are needed. -/
theorem lemma5 {d n : ℕ} {Z : Type*} {f : E d → E n} {B : Z → E d → E d}
    {a b : Parameters d} {z : Z}
    (hf : Function.Injective f) (hB : Function.Injective (B z)) (h0 : B z 0 = 0)
    (ha : 0 < a.1) (hb : 0 < b.1) (hxa : a.2.1 ≠ a.2.2) (hxb : b.2.1 ≠ b.2.2)
    (hab : a ≠ b) (zero : testMap f B a b z = 0) : InscribesTrapezoid f ∨ ThreeCollinear f := by
  let center (p : Parameters d) := p.2.1 + p.2.2
  let offset (p : Parameters d) := B z (p.2.1 - p.2.2)
  let u (p : Parameters d) := center p + offset p
  let v (p : Parameters d) := center p - offset p
  have diff (p : Parameters d) (hne : p.2.1 ≠ p.2.2) : u p ≠ v p :=
    endpoints_ne (center p) (fun eq => hne (sub_eq_zero.mp (hB (eq.trans h0.symm))))
  have va := diff a hxa
  have vb := diff b hxb
  have scale : a.1 • (f (u a)-f (v a)) = b.1 • (f (u b)-f (v b)) := sub_eq_zero.mp zero
  have nz : f (u a)-f (v a) ≠ 0 := sub_ne_zero.mpr fun eq => va (hf eq)
  apply classify_chords f va vb _ _ ha hb scale
  · rintro ⟨hu,hv⟩
    have sep := sum_diff_injective (x := center a) (y := offset a) hu hv
    have params := sum_diff_injective sep.1 (hB sep.2)
    rw [← hu,← hv] at scale
    exact hab (Prod.ext ((smul_left_inj nz).mp scale) (Prod.ext params.1 params.2))
  · rintro ⟨hu,hv⟩
    rw [← hu,← hv] at scale
    have eq : a.1 • (f (u a)-f (v a)) = (-b.1) • (f (u a)-f (v a)) := by
      simpa only [neg_smul,← smul_neg,neg_sub] using scale
    have bad := (smul_left_inj nz).mp eq
    linarith

end Trapezoid
