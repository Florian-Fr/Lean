module

public import TopComb.Index.Products.Spheres

@[expose] public section

/-!
# Hopf's theorem for maps odd in each variable, and Ramos's mixed lemma

Corollaries of the Borsuk–Ulam theorem for products of spheres (`Products.exists_zero_sphere`):

* `oddSphere_zero`: an odd map `Sᵐ → ℝᵐ` has a zero (Borsuk–Ulam, including `m = 0`).
* `hopf_multi`: if `n₀, …, n_{k-1}` have pairwise disjoint binary digits, every continuous map
  `∏ S^{nᵢ} → ℝ^{∑ nᵢ}` that is odd in each variable has a zero; `hopf` and `hopf3` are the cases
  of two and three factors, and `hopf_heights` the form for free `ℤ/2`-spaces of given exact
  cup-heights.
* `ramos_mixed`: a map `S^p × S^q → ℝ^a × ℝ^b × ℝ^c`, `p + q = a + b + c`, odd in both variables on
  the first block, in the first variable only on the second block and in the second variable only
  on the third block, has a zero when `p - b` and `q - c` have disjoint binary digits.
* `Conf₂ X`, `Conf₂.swap` (with `Conf₂.swap_involutive`, `Conf₂.continuous_swap`,
  `Conf₂.swap_ne`), `hopf_conf₂`: Hopf's theorem with the first sphere replaced by the
  ordered configuration space of two distinct points of `X`, given an equivariant map from
  the sphere.

The disjoint-digit condition is Lucas's criterion for the oddness of the multinomial coefficient
(`odd_multinomial_iff`), the coefficient of `u₀^{n₀} ⋯ u_{k-1}^{n_{k-1}}` in `(∑ uᵢ)^{∑ nᵢ}`.
-/

noncomputable section

namespace TopComb

open Examples Products

/-- Hopf's theorem for `k` factors with a target dimension `N = ∑ nᵢ`. -/
theorem exists_zero_sphere_of_disjointBits {k N : ℕ} (n : Fin k → ℕ) (hN : N = ∑ i, n i)
    (hbits : Pairwise fun i j => DisjointBits (n i) (n j))
    (F : (∀ i, Sphere (n i)) → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (hodd : ∀ x i, F (Function.update x i (-x i)) = -F x) : ∃ x, F x = 0 :=
  exists_zero_sphere n (fun _ => Finset.univ) hN
    (by rw [choiceCount_univ n hN]; exact (odd_multinomial_iff n).mpr hbits) F hF
    (fun x i j => by rw [hodd]; simp)

/-- **Hopf's theorem for several factors.** If `n₀, …, n_{k-1}` have pairwise disjoint binary
digits, every continuous map `∏ S^{nᵢ} → ℝ^{∑ nᵢ}` that is odd in each variable has a zero.
Proposition 3.2 of arXiv:2010.11996 for spheres; H. Hopf, *Ein topologischer Beitrag zur reellen
Algebra*, Comment. Math. Helv. 13 (1941), 219–239, for two factors. -/
theorem hopf_multi {k : ℕ} (n : Fin k → ℕ) (hbits : Pairwise fun i j => DisjointBits (n i) (n j))
    (F : (∀ i, Sphere (n i)) → EuclideanSpace ℝ (Fin (∑ i, n i))) (hF : Continuous F)
    (hodd : ∀ x i, F (Function.update x i (-x i)) = -F x) : ∃ x, F x = 0 :=
  exists_zero_sphere_of_disjointBits n rfl hbits F hF hodd

/-- **Hopf's theorem for free `ℤ/2`-spaces of given heights.** Let `pᵢ : Eᵢ → Bᵢ` be principal
double covers whose characteristic classes have exact cup-heights `hᵢ` with pairwise disjoint
binary digits. Then every continuous map `∏ Eᵢ → ℝ^{∑ hᵢ}` that is odd under each deck
transformation has a zero. Proposition 3.2 of arXiv:2010.11996. -/
theorem hopf_heights {k : ℕ} {E B : Fin k → Type}
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (B i)] [∀ i, MulAction ℤˣ (E i)]
    {p : ∀ i, C(E i, B i)} (hp : ∀ i, IsQuotientCoveringMap (p i) ℤˣ) (h : Fin k → ℕ)
    (htop : ∀ i, Height.mono (Height.DoubleCover.w₁ (hp i)) (h i) ≠ 0)
    (hvan : ∀ i, Height.mono (Height.DoubleCover.w₁ (hp i)) (h i + 1) = 0)
    (hbits : Pairwise fun i j => DisjointBits (h i) (h j))
    (F : (∀ i, E i) → Fin (∑ i, h i) → ℝ) (hF : Continuous F)
    (hodd : ∀ x i, F (Function.update x i ((-1 : ℤˣ) • x i)) = -F x) : ∃ x, F x = 0 :=
  exists_zero_of_heights hp h htop hvan (fun _ => Finset.univ) rfl
    (by rw [choiceCount_univ h rfl]; exact (odd_multinomial_iff h).mpr hbits) F hF
    (fun x i j => by rw [hodd]; simp)

/-- **Borsuk–Ulam.** An odd map `Sᵐ → ℝᵐ` has a zero, in every dimension including zero. -/
theorem oddSphere_zero {m : ℕ} (F : C(Sphere m, EuclideanSpace ℝ (Fin m)))
    (ho : ∀ x, F (-x) = -F x) : ∃ x, F x = 0 := by
  obtain ⟨x, hx⟩ := exists_zero_sphere_of_disjointBits (fun _ : Fin 1 => m) (by simp)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun x => F (x 0))
    (F.continuous.comp (continuous_apply 0)) (fun x i => by
      obtain rfl := Subsingleton.elim i 0
      simp [ho])
  exact ⟨x 0, hx⟩

/-- **Hopf's theorem** (Lemma 6 of arXiv:2109.05985; H. Hopf, *Ein topologischer Beitrag zur
reellen Algebra*, Comment. Math. Helv. 13 (1941), 219–239). If `m` and `q` share no binary
digit `1`, every continuous map `Sᵐ × S^q → ℝ^{m+q}` that is odd in each variable has a zero.
This includes `m = 0` and `q = 0`. -/
theorem hopf {m q : ℕ} (hbits : DisjointBits m q)
    (F : Sphere m × Sphere q → EuclideanSpace ℝ (Fin (m+q))) (hF : Continuous F)
    (hl : ∀ x y, F (-x,y) = -F (x,y)) (hr : ∀ x y, F (x,-y) = -F (x,y)) : ∃ z, F z = 0 := by
  obtain ⟨x, hx⟩ := exists_zero_sphere_of_disjointBits ![m, q] (by simp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hbits
      · exact hbits.symm
      · exact (hij rfl).elim)
    (fun x => F (x 0, x 1)) (hF.comp ((continuous_apply 0).prodMk (continuous_apply 1)))
    (fun x i => by
      fin_cases i
      · change F (Function.update x 0 (-x 0) 0, Function.update x 0 (-x 0) 1) = _
        rw [Function.update_self, Function.update_of_ne (by decide)]
        exact hl (x 0) (x 1)
      · change F (Function.update x 1 (-x 1) 0, Function.update x 1 (-x 1) 1) = _
        rw [Function.update_self, Function.update_of_ne (by decide)]
        exact hr (x 0) (x 1))
  exact ⟨_, hx⟩

/-- **Hopf's theorem for three factors** (the three-factor Hopf lemma of arXiv:2109.05985). If
`m`, `p`, `q` have pairwise disjoint binary digits, every continuous map
`Sᵐ × Sᵖ × S^q → ℝ^{m+p+q}` that is odd in each variable has a zero. This includes
zero-dimensional spheres. -/
theorem hopf3 {m p q : ℕ} (hmp : DisjointBits m p) (hmq : DisjointBits m q)
    (hpq : DisjointBits p q)
    (F : Sphere m × Sphere p × Sphere q → EuclideanSpace ℝ (Fin (m+p+q))) (hF : Continuous F)
    (h₁ : ∀ x y z, F (-x,y,z) = -F (x,y,z)) (h₂ : ∀ x y z, F (x,-y,z) = -F (x,y,z))
    (h₃ : ∀ x y z, F (x,y,-z) = -F (x,y,z)) : ∃ w, F w = 0 := by
  obtain ⟨x, hx⟩ := exists_zero_sphere_of_disjointBits ![m, p, q]
    (by simp [Fin.sum_univ_succ, add_assoc])
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim
        | exact hmp | exact hmq | exact hpq
        | exact hmp.symm | exact hmq.symm | exact hpq.symm)
    (fun x => F (x 0, x 1, x 2))
    (hF.comp ((continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))))
    (fun x i => by
      fin_cases i
      · change F (Function.update x 0 (-x 0) 0, Function.update x 0 (-x 0) 1,
          Function.update x 0 (-x 0) 2) = _
        rw [Function.update_self, Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]
        exact h₁ (x 0) (x 1) (x 2)
      · change F (Function.update x 1 (-x 1) 0, Function.update x 1 (-x 1) 1,
          Function.update x 1 (-x 1) 2) = _
        rw [Function.update_self, Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]
        exact h₂ (x 0) (x 1) (x 2)
      · change F (Function.update x 2 (-x 2) 0, Function.update x 2 (-x 2) 1,
          Function.update x 2 (-x 2) 2) = _
        rw [Function.update_self, Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]
        exact h₃ (x 0) (x 1) (x 2))
  exact ⟨_, hx⟩

/-- The concatenation `ℝ^a × ℝ^b × ℝ^c → ℝ^{a+b+c}`. -/
def appendE {a b c : ℕ} (u : EuclideanSpace ℝ (Fin a)) (v : EuclideanSpace ℝ (Fin b))
    (w : EuclideanSpace ℝ (Fin c)) : EuclideanSpace ℝ (Fin (a+b+c)) :=
  WithLp.toLp 2 (Fin.append (Fin.append (WithLp.ofLp u) (WithLp.ofLp v)) (WithLp.ofLp w))

theorem appendE_left_left {a b c : ℕ} (u : EuclideanSpace ℝ (Fin a))
    (v : EuclideanSpace ℝ (Fin b)) (w : EuclideanSpace ℝ (Fin c)) (j : Fin a) :
    appendE u v w (Fin.castAdd c (Fin.castAdd b j)) = u j := by
  simp [appendE]

theorem appendE_left_right {a b c : ℕ} (u : EuclideanSpace ℝ (Fin a))
    (v : EuclideanSpace ℝ (Fin b)) (w : EuclideanSpace ℝ (Fin c)) (j : Fin b) :
    appendE u v w (Fin.castAdd c (Fin.natAdd a j)) = v j := by
  simp [appendE]

theorem appendE_right {a b c : ℕ} (u : EuclideanSpace ℝ (Fin a))
    (v : EuclideanSpace ℝ (Fin b)) (w : EuclideanSpace ℝ (Fin c)) (j : Fin c) :
    appendE u v w (Fin.natAdd (a+b) j) = w j := by
  simp [appendE]

theorem continuous_appendE {a b c : ℕ} :
    Continuous fun z : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) ×
      EuclideanSpace ℝ (Fin c) => appendE z.1 z.2.1 z.2.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      exact (continuous_apply j).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.comp continuous_snd))
  | right j =>
    simp only [Fin.append_right]
    exact (continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_snd))

/-- **Ramos's mixed lemma** (Lemma 3.3 of arXiv:2010.11996, Lemma 4.2 of arXiv:2107.09816). Let
`p + q = a + b + c` with `b ≤ p`, `c ≤ q`, and let `p - b` and `q - c` have disjoint binary
digits. Every continuous map `F : S^p × S^q → ℝ^a × ℝ^b × ℝ^c` that is odd in both variables on
`ℝ^a`, odd in the first and even in the second variable on `ℝ^b`, and even in the first and odd
in the second variable on `ℝ^c` has a zero. -/
theorem ramos_mixed {p q a b c : ℕ} (hdim : p + q = a + b + c) (hb : b ≤ p) (hc : c ≤ q)
    (hbits : DisjointBits (p - b) (q - c))
    (F : Sphere p × Sphere q →
      EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) × EuclideanSpace ℝ (Fin c))
    (hF : Continuous F)
    (h₁ : ∀ x y, F (-x, y) = (-(F (x,y)).1, -(F (x,y)).2.1, (F (x,y)).2.2))
    (h₂ : ∀ x y, F (x, -y) = (-(F (x,y)).1, (F (x,y)).2.1, -(F (x,y)).2.2)) :
    ∃ z, F z = 0 := by
  let ψ (x : ∀ i, Sphere (![p, q] i)) : Sphere p × Sphere q := (x 0, x 1)
  have hψ0 (x : ∀ i, Sphere (![p, q] i)) :
      ψ (Function.update x 0 (-x 0)) = (-(ψ x).1, (ψ x).2) :=
    Prod.ext (Function.update_self (0 : Fin 2) (-x 0) x)
      (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) (-x 0) x)
  have hψ1 (x : ∀ i, Sphere (![p, q] i)) :
      ψ (Function.update x 1 (-x 1)) = ((ψ x).1, -(ψ x).2) :=
    Prod.ext (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) (-x 1) x)
      (Function.update_self (1 : Fin 2) (-x 1) x)
  let G (x : ∀ i, Sphere (![p, q] i)) : EuclideanSpace ℝ (Fin (a+b+c)) :=
    appendE (F (ψ x)).1 (F (ψ x)).2.1 (F (ψ x)).2.2
  have hG : Continuous G := continuous_appendE.comp
    (hF.comp ((continuous_apply 0).prodMk (continuous_apply 1)))
  have hodd : Odd (choiceCount ![p, q] (twoChars a b c)) := by
    rw [choiceCount_two hdim hb hc, show a = p - b + (q - c) by omega]
    exact (odd_choose_iff_disjointBits _ _).mpr hbits
  obtain ⟨x, hx⟩ := exists_zero_sphere ![p, q] (twoChars a b c) (by simp; omega) hodd G hG
    (fun x i j => by
      fin_cases i
      · change appendE (F (ψ (Function.update x 0 (-x 0)))).1
          (F (ψ (Function.update x 0 (-x 0)))).2.1 (F (ψ (Function.update x 0 (-x 0)))).2.2 j =
          (if (0 : Fin 2) ∈ twoChars a b c j then -1 else 1) * G x j
        rw [hψ0, h₁]
        induction j using Fin.addCases with
        | left j =>
          induction j using Fin.addCases with
          | left j => simp [G, appendE_left_left, twoChars]
          | right j => simp [G, appendE_left_right, twoChars]
        | right j => simp [G, appendE_right, twoChars]
      · change appendE (F (ψ (Function.update x 1 (-x 1)))).1
          (F (ψ (Function.update x 1 (-x 1)))).2.1 (F (ψ (Function.update x 1 (-x 1)))).2.2 j =
          (if (1 : Fin 2) ∈ twoChars a b c j then -1 else 1) * G x j
        rw [hψ1, h₂]
        induction j using Fin.addCases with
        | left j =>
          induction j using Fin.addCases with
          | left j => simp [G, appendE_left_left, twoChars]
          | right j => simp [G, appendE_left_right, twoChars]
        | right j => simp [G, appendE_right, twoChars])
  refine ⟨(x 0, x 1), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · ext j
    simpa [G, appendE_left_left] using congrArg (· (Fin.castAdd c (Fin.castAdd b j))) hx
  · ext j
    simpa [G, appendE_left_right] using congrArg (· (Fin.castAdd c (Fin.natAdd a j))) hx
  · ext j
    simpa [G, appendE_right] using congrArg (· (Fin.natAdd (a+b) j)) hx

/-- The ordered configuration space of two distinct points. -/
abbrev Conf₂ (X : Type*) := {p : X × X // p.1 ≠ p.2}

/-- The involution of the ordered configuration space. -/
def Conf₂.swap {X : Type*} (p : Conf₂ X) : Conf₂ X := ⟨p.val.swap, p.property.symm⟩

theorem Conf₂.swap_involutive (X : Type*) : Function.Involutive (Conf₂.swap (X := X)) :=
  fun _ => rfl

theorem Conf₂.continuous_swap (X : Type*) [TopologicalSpace X] :
    Continuous (Conf₂.swap (X := X)) :=
  (_root_.continuous_swap.comp continuous_subtype_val).subtype_mk _

theorem Conf₂.swap_ne {X : Type*} (p : Conf₂ X) : Conf₂.swap p ≠ p := fun h =>
  p.2 (congrArg (fun q : Conf₂ X => q.1.2) h)

/-- **Hopf's theorem on a configuration space** (Corollary 7 of arXiv:2109.05985). If `m` and `q`
share no binary digit `1` and there is a continuous map `e : Sᵐ → Conf₂ X` with
`e (-x) = swap (e x)`, every continuous map `Conf₂ X × S^q → ℝ^{m+q}` that is odd under the swap
and in the sphere variable has a zero. -/
theorem hopf_conf₂ {X : Type*} [TopologicalSpace X] {m q : ℕ} (hbits : DisjointBits m q)
    (e : Sphere m → Conf₂ X) (he : Continuous e) (hswap : ∀ x, e (-x) = Conf₂.swap (e x))
    (F : Conf₂ X × Sphere q → EuclideanSpace ℝ (Fin (m+q))) (hF : Continuous F)
    (hl : ∀ a y, F (Conf₂.swap a,y) = -F (a,y)) (hr : ∀ a y, F (a,-y) = -F (a,y)) :
    ∃ z, F z = 0 := by
  obtain ⟨⟨x,y⟩, h⟩ := hopf hbits (fun p => F (e p.1,p.2))
    (hF.comp ((he.comp continuous_fst).prodMk continuous_snd))
    (fun x y => by simpa only [hswap] using hl (e x) y) (fun x y => hr (e x) y)
  exact ⟨(e x,y), h⟩

end TopComb
