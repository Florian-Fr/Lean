module

public import TopComb.HomPlus.CycleCohomology
public import TopComb.HomPlus.CycleRetract
public import TopComb.HomPlus.ProperCohomology
public import TopComb.HomPlus.ResidueCocycles
public import TopComb.HomPlus.SecondPageComplete
public import TopComb.HomPlus.SequenceSplitting

/-!
# The cohomology of the cells of `Hom₊(C_m, K_n)` with full support

Let `m, n ≥ 4`, let `R` be a principal ideal domain, and let `X` be the complex of the cells of
`Hom₊(C_m, K_n)` whose support is not the set of all vertices of the cycle. The cells with full
support are the cells of `Hom(C_m, K_n)`, and there is a long exact sequence

`⋯ → Hʲ(Hom₊(C_m, K_n)) → Hʲ(X) → H^{j+2-m}(Hom(C_m, K_n)) → H^{j+1}(Hom₊(C_m, K_n)) → ⋯`.

The cohomology of `Hom₊(C_m, K_n)` is concentrated in the degree `N = n k - 1`, `k = ⌊(m + 1) / 3⌋`.
The restriction `f` to `X` in the degree `N` is surjective for `m = 3 k`, it is zero for
`m = 3 k - 1`, and it is the inclusion of a direct summand for `m = 3 k + 1`.

* `JoinComplex.exact_top_degree`: the part of this sequence around the degree `N`.
* `JoinComplex.nonempty_homology_fullCells_zero_equiv`: `H⁰(Hom(C_m, K_n); R) ≅ R`.
* `JoinComplex.nonempty_homology_fullCells_equiv`: for `i ≥ 1` the module `Hⁱ(Hom(C_m, K_n); R)` is
  the part of degree `i` of the product of the modules `ker δ_t` in the degree `t (n - 3)` and
  `coker δ_t` in the degree `t (n - 3) + 1`, for `1 ≤ t ≤ (m - 2) / 3`, and of a free module of rank
  `lastRank m n` in the degree `lastDegree m n`. Here `δ_t` is the multiplication by
  `1 - (-1)^{(m+t+1)(n+1)}`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.2,
  Theorem 20.27 and the sequence (20.24), pp. 374–376.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

variable {m n : ℕ} {R : Type} [CommRing R]

/-! ### The parts of the answer -/

/-- The rank of the last part of the cohomology of `Hom(C_m, K_n)`: `2^n - 3` if `3` divides `m`,
and `1` otherwise. -/
def lastRank (m n : ℕ) : ℕ := if 3 ∣ m then 2 ^ n - 3 else 1

/-- The degree of the last part of the cohomology of `Hom(C_m, K_n)`: with `k = ⌊(m + 1) / 3⌋` it is
`n k - m + 2` for `m = 3 k + 1`, and `n k - m` for `m = 3 k` and `m = 3 k - 1`. -/
def lastDegree (m n : ℕ) : ℕ :=
  if m % 3 = 1 then n * ((m + 1) / 3) - m + 2 else n * ((m + 1) / 3) - m

variable (m n R) in
/-- The part of degree `i` of the free module of rank `lastRank m n` placed in the degree
`lastDegree m n`. -/
abbrev LastPart (i : ℕ) : Type := InDegree (Fin (lastRank m n) → R) (lastDegree m n) i

variable (m n R) in
/-- The part with the index `t = K + 1` of the kernels can be split off. -/
def belowPartSucc (K i : ℕ) : BelowPart m n R (K + 1) i ≃ₗ[R] BelowPart m n R K i ×
    InDegree (LinearMap.ker (signDefect m n R (ModuleCat.of R R) (K + 1)))
      ((K + 1) * (n - 3)) i where
  toFun f := (fun s => f s.castSucc, f (Fin.last K))
  invFun x := Fin.snoc (α := fun s : Fin (K + 1) =>
    InDegree (LinearMap.ker (signDefect m n R (ModuleCat.of R R) (s + 1)))
      ((s + 1) * (n - 3)) i) x.1 x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun s => by
    refine Fin.lastCases ?_ (fun s => ?_) s
    · exact Fin.snoc_last _ _
    · exact Fin.snoc_castSucc _ _ _
  right_inv x := Prod.ext
    (funext fun s => Fin.snoc_castSucc (α := fun s : Fin (K + 1) =>
      InDegree (LinearMap.ker (signDefect m n R (ModuleCat.of R R) (s + 1)))
        ((s + 1) * (n - 3)) i) x.2 x.1 s)
    (Fin.snoc_last (α := fun s : Fin (K + 1) =>
      InDegree (LinearMap.ker (signDefect m n R (ModuleCat.of R R) (s + 1)))
        ((s + 1) * (n - 3)) i) x.2 x.1)

variable (m n R) in
/-- The part with the index `t = K + 1` of the cokernels can be split off. -/
def topPartSucc (K i : ℕ) : TopPart m n R (K + 1) i ≃ₗ[R] TopPart m n R K i ×
    InDegree (ModuleCat.of R R ⧸ LinearMap.range (signDefect m n R (ModuleCat.of R R) (K + 1)))
      ((K + 1) * (n - 3) + 1) i where
  toFun f := (fun s => f s.castSucc, f (Fin.last K))
  invFun x := Fin.snoc (α := fun s : Fin (K + 1) =>
    InDegree (ModuleCat.of R R ⧸ LinearMap.range (signDefect m n R (ModuleCat.of R R) (s + 1)))
      ((s + 1) * (n - 3) + 1) i) x.1 x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun s => by
    refine Fin.lastCases ?_ (fun s => ?_) s
    · exact Fin.snoc_last _ _
    · exact Fin.snoc_castSucc _ _ _
  right_inv x := Prod.ext
    (funext fun s => Fin.snoc_castSucc (α := fun s : Fin (K + 1) =>
      InDegree (ModuleCat.of R R ⧸ LinearMap.range (signDefect m n R (ModuleCat.of R R) (s + 1)))
        ((s + 1) * (n - 3) + 1) i) x.2 x.1 s)
    (Fin.snoc_last (α := fun s : Fin (K + 1) =>
      InDegree (ModuleCat.of R R ⧸ LinearMap.range (signDefect m n R (ModuleCat.of R R) (s + 1)))
        ((s + 1) * (n - 3) + 1) i) x.2 x.1)

/-- The degree of the residue part is `n k - m + 1` for `m = 3 k`. -/
theorem subsingleton_residuePart {i : ℕ} (h : 3 ∣ m → i ≠ m / 3 * (n - 3) + 1) :
    Subsingleton (ResiduePart m n R i) := ⟨fun x y => funext fun h' => by
  have := InDegree.subsingleton (Γ := Fin 3 → ModuleCat.of R R) (h h'.down)
  exact Subsingleton.elim _ _⟩

theorem subsingleton_belowPart {K i : ℕ} (h : ∀ t, 0 < t → t ≤ K → i ≠ t * (n - 3)) :
    Subsingleton (BelowPart m n R K i) :=
  InDegree.subsingleton_pi fun s => h _ (by omega) (by omega)

theorem subsingleton_topPart {K i : ℕ} (h : ∀ t, 0 < t → t ≤ K → i ≠ t * (n - 3) + 1) :
    Subsingleton (TopPart m n R K i) :=
  InDegree.subsingleton_pi fun s => h _ (by omega) (by omega)

/-- The cokernel of `δ_t` is a torsion module or isomorphic to `R`. -/
theorem coker_signDefect_torsion_or (m n : ℕ) (R : Type) [CommRing R] (t : ℕ) :
    (∀ x : ModuleCat.of R R ⧸ LinearMap.range (signDefect m n R (ModuleCat.of R R) t),
      ∃ r : R, r ≠ 0 ∧ r • x = 0) ∨
    Nonempty ((ModuleCat.of R R ⧸ LinearMap.range (signDefect m n R (ModuleCat.of R R) t))
      ≃ₗ[R] R) := by
  by_cases h : signDefect m n R (ModuleCat.of R R) t = 0
  · exact Or.inr (nonempty_coker_signDefect_equiv h)
  · have h₁ : Odd ((m + t + 1) * (n + 1)) :=
      (Nat.even_or_odd _).resolve_left fun h' => h (signDefect_of_even h')
    refine Or.inl fun x => ⟨2, fun h₂ => h (signDefect_of_two_eq_zero h₂), ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨x, ?_⟩
    rw [signDefect_of_odd h₁]
    rfl

/-- The part of degree `i` of the product of the cokernels is a torsion module or isomorphic to
`R`. -/
theorem topPart_torsion_or [Nontrivial R] (hn : 4 ≤ n) (K i : ℕ) :
    (∀ x : TopPart m n R K i, ∃ r : R, r ≠ 0 ∧ r • x = 0) ∨
      Nonempty (TopPart m n R K i ≃ₗ[R] R) := by
  by_cases h : ∃ s : Fin K, i = (s + 1) * (n - 3) + 1
  · obtain ⟨s, h⟩ := h
    obtain ⟨e⟩ := InDegree.nonempty_pi_equiv (i := i) R
      (G := fun s : Fin K => ModuleCat.of R R ⧸
        LinearMap.range (signDefect m n R (ModuleCat.of R R) (s + 1)))
      (D := fun s => (s + 1) * (n - 3) + 1) s (fun s' => by
        refine (Eq.congr_left h).trans ?_
        rw [Nat.add_right_cancel_iff, mul_sub_three_inj hn, Fin.ext_iff]
        omega)
    refine (coker_signDefect_torsion_or m n R (s + 1)).imp (fun h' x => ?_) fun ⟨e'⟩ => ⟨e ≪≫ₗ e'⟩
    obtain ⟨r, hr, hx⟩ := h' (e x)
    exact ⟨r, hr, e.injective (by rw [map_smul, hx, map_zero])⟩
  · push Not at h
    have : Subsingleton (TopPart m n R K i) := InDegree.subsingleton_pi h
    exact Or.inl fun x => ⟨1, one_ne_zero, Subsingleton.elim _ _⟩

/-- For `m = 3 k + 1` the map `δ_k` is zero. -/
theorem signDefect_eq_zero_of_mod {k : ℕ} (hk : m = 3 * k + 1) :
    signDefect m n R (ModuleCat.of R R) k = 0 :=
  signDefect_of_even (Even.mul_right ⟨2 * k + 1, by omega⟩ _)

/-- **The long exact sequence around the top degree.** Let `m = p + 1`, let `N = n k - 1` with
`k = ⌊(m + 1) / 3⌋` be the degree of the cohomology of `Hom₊(C_m, K_n)`, and let `X` be the complex
of the cells with proper support. Then

`0 → H^{N-1}(X) → H^{i}(Hom(C_m, K_n)) → H^N(Hom₊(C_m, K_n)) → H^N(X) → H^{i+1}(Hom(C_m, K_n)) → 0`

is exact, for `i + m = n k`. -/
theorem exact_top_degree {p j i : ℕ} (M : ModuleCat.{0} R) (hp : 1 ≤ p)
    (hn : 1 ≤ n) (hj : j + 1 = i + p) (h0 : j ≠ 0)
    (hi : i + p + 1 = n * ((p + 1 + 1) / 3)) :
    Function.Injective (properToFull R (cyclePlus (p + 1) (Fin n)) M (Fintype.card_fin _) hj) ∧
    Function.Exact (properToFull R (cyclePlus (p + 1) (Fin n)) M (Fintype.card_fin _) hj)
      (fullToHomology R (cyclePlus (p + 1) (Fin n)) M i (Fintype.card_fin _)) ∧
    Function.Exact (fullToHomology R (cyclePlus (p + 1) (Fin n)) M i (Fintype.card_fin _))
      (homologyToProper R (cyclePlus (p + 1) (Fin n)) M (i + p)) ∧
    Function.Exact (homologyToProper R (cyclePlus (p + 1) (Fin n)) M (i + p))
      (properToFull R (cyclePlus (p + 1) (Fin n)) M (Fintype.card_fin _)
        (Nat.add_right_comm i p 1)) ∧
    Function.Surjective (properToFull R (cyclePlus (p + 1) (Fin n)) M (Fintype.card_fin _)
      (Nat.add_right_comm i p 1)) := by
  have h₁ := subsingleton_homology_cyclePlus_of (R := R) M (m := p + 1) (n := n) (j := j)
    (by omega) hn h0 (by omega)
  have h₂ := subsingleton_homology_cyclePlus_of (R := R) M (m := p + 1) (n := n)
    (j := i + 1 + p) (by omega) hn (by omega) (by omega)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, exact_properToFull_fullToHomology _ hj,
    exact_fullToHomology_homologyToProper _, exact_homologyToProper_properToFull _ _, fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := (exact_homologyToProper_properToFull _ hj x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  · exact (exact_properToFull_fullToHomology _ _ y).1 (Subsingleton.elim _ _)

variable [NeZero m] [IsDomain R] [IsPrincipalIdealRing R]

/-- **The splitting of the long exact sequence**: `Hⁱ(Hom(C_m, K_n); R)` is the product of the
cokernel of `Hʲ(Hom₊(C_m, K_n); R) → Hʲ(X; R)` and of the kernel of
`H^{j+1}(Hom₊(C_m, K_n); R) → H^{j+1}(X; R)`, for `j + 2 = i + m`. -/
theorem nonempty_homology_fullCells_equiv_coker_prod_ker (hm : 4 ≤ m) (hn : 4 ≤ n) {i j : ℕ}
    (hj : j + 2 = i + m) :
    Nonempty ((ProductComplex.cellCochainComplex R (cyclePlus m (Fin n)).fullCells
        (ModuleCat.of R R)).homology i ≃ₗ[R]
      ((cochainComplex R (cycleProper m n) (ModuleCat.of R R)).homology j ⧸
        LinearMap.range (homologyToProper R (cyclePlus m (Fin n)) (ModuleCat.of R R) j)) ×
      LinearMap.ker (homologyToProper R (cyclePlus m (Fin n)) (ModuleCat.of R R) (j + 1))) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hk : Fintype.card (Fin (p + 1)) = p + 1 := Fintype.card_fin _
  have hj' : j + 1 = i + p := by omega
  have hfree : Module.Free R
      ((cochainComplex R (cyclePlus (p + 1) (Fin n)) (ModuleCat.of R R)).homology (i + p)) := by
    by_cases h : i + p + 1 = n * ((p + 1 + 1) / 3)
    · obtain ⟨e⟩ := nonempty_homology_cyclePlus_equiv (R := R) (ModuleCat.of R R) (m := p + 1)
        (by omega) (by omega) (by omega) h
      exact Module.Free.of_equiv e.symm
    · have := subsingleton_homology_cyclePlus_of (R := R) (ModuleCat.of R R) (m := p + 1)
        (by omega) (by omega) (by omega) h
      infer_instance
  have hfin : Module.Finite R
      ((cochainComplex R (cyclePlus (p + 1) (Fin n)) (ModuleCat.of R R)).homology (i + p)) := by
    by_cases h : i + p + 1 = n * ((p + 1 + 1) / 3)
    · obtain ⟨e⟩ := nonempty_homology_cyclePlus_equiv (R := R) (ModuleCat.of R R) (m := p + 1)
        (by omega) (by omega) (by omega) h
      exact Module.Finite.equiv e.symm
    · have := subsingleton_homology_cyclePlus_of (R := R) (ModuleCat.of R R) (m := p + 1)
        (by omega) (by omega) (by omega) h
      infer_instance
  have h := nonempty_equiv_coker_prod_ker
    (exact_homologyToProper_properToFull (R := R) (L := cyclePlus (p + 1) (Fin n))
      (M := ModuleCat.of R R) hk hj')
    (exact_properToFull_fullToHomology hk hj') (exact_fullToHomology_homologyToProper hk)
  rwa [← hj'] at h

omit [NeZero m] [IsDomain R] [IsPrincipalIdealRing R] in
/-- The cokernel of the restriction in the degrees in which the cohomology of `Hom₊(C_m, K_n)` is
zero. -/
theorem nonempty_coker_homologyToProper_equiv (hm : 4 ≤ m) (hn : 4 ≤ n) {j : ℕ} (h0 : j ≠ 0)
    (hj : j + 1 ≠ n * ((m + 1) / 3)) :
    Nonempty (((cochainComplex R (cycleProper m n) (ModuleCat.of R R)).homology j ⧸
      LinearMap.range (homologyToProper R (cyclePlus m (Fin n)) (ModuleCat.of R R) j)) ≃ₗ[R]
        (cochainComplex R (cycleProper m n) (ModuleCat.of R R)).homology j) := by
  have := subsingleton_homology_cyclePlus_of (R := R) (ModuleCat.of R R) (m := m) (n := n)
    (by omega) (by omega) h0 hj
  exact ⟨Submodule.quotEquivOfEqBot _ (eq_bot_iff.2 fun _ ⟨x, hx⟩ => by
    rw [← hx, Subsingleton.elim x 0, map_zero]
    exact zero_mem _)⟩

omit [NeZero m] [IsDomain R] [IsPrincipalIdealRing R] in
/-- The kernel of the restriction in the degrees in which the cohomology of `Hom₊(C_m, K_n)` is
zero. -/
theorem subsingleton_ker_homologyToProper (hm : 4 ≤ m) (hn : 4 ≤ n) {j : ℕ} (h0 : j ≠ 0)
    (hj : j + 1 ≠ n * ((m + 1) / 3)) :
    Subsingleton (LinearMap.ker
      (homologyToProper R (cyclePlus m (Fin n)) (ModuleCat.of R R) j)) := by
  have := subsingleton_homology_cyclePlus_of (R := R) (ModuleCat.of R R) (m := m) (n := n)
    (by omega) (by omega) h0 hj
  infer_instance

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- For `m = 3 k + 1` the restriction is injective. -/
theorem subsingleton_ker_homologyToProper_of_mod (hm : 4 ≤ m) (hn : 4 ≤ n) (h : m % 3 = 1)
    (j : ℕ) : Subsingleton (LinearMap.ker
      (homologyToProper R (cyclePlus m (Fin n)) (ModuleCat.of R R) j)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g, hg⟩ := exists_leftInverse_homologyToProper (n := n) (R := R) (m := m) (k := m / 3)
    (by omega) (by omega) (ModuleCat.of R R) j
  refine Submodule.subsingleton_iff_eq_bot.2 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
  exact (congrArg (· x) hg).symm.trans ((congrArg g hx).trans (map_zero g))

/-- **`H⁰(Hom(C_m, K_n); R) ≅ R`** for `m, n ≥ 4`. -/
theorem nonempty_homology_fullCells_zero_equiv (hm : 4 ≤ m) (hn : 4 ≤ n) :
    Nonempty ((ProductComplex.cellCochainComplex R (cyclePlus m (Fin n)).fullCells
      (ModuleCat.of R R)).homology 0 ≃ₗ[R] R) := by
  have hk : m ≤ 4 * ((m + 1) / 3) := by omega
  have hk' := Nat.mul_le_mul_right ((m + 1) / 3) hn
  obtain ⟨e⟩ := nonempty_homology_fullCells_equiv_coker_prod_ker (R := R) hm hn (i := 0)
    (j := m - 2) (by omega)
  obtain ⟨e₁⟩ := nonempty_coker_homologyToProper_equiv (R := R) hm hn (j := m - 2) (by omega)
    (by omega)
  obtain ⟨e₂⟩ := nonempty_homology_cycleProper_bottom_equiv (R := R) (M := ModuleCat.of R R) hm hn
  have : Subsingleton (LinearMap.ker
      (homologyToProper R (cyclePlus m (Fin n)) (ModuleCat.of R R) (m - 2 + 1))) := by
    by_cases h : m % 3 = 1
    · exact subsingleton_ker_homologyToProper_of_mod hm hn h _
    · exact subsingleton_ker_homologyToProper hm hn (by omega) (by omega)
  exact ⟨e ≪≫ₗ (equivProdOfSubsingleton R _ _).symm ≪≫ₗ e₁ ≪≫ₗ e₂⟩

/-- The case `m = 3 k`. -/
theorem nonempty_homology_fullCells_equiv_of_dvd (hm : 4 ≤ m) (hn : 4 ≤ n) (h3 : 3 ∣ m) {i : ℕ}
    (hi : 1 ≤ i) :
    Nonempty ((ProductComplex.cellCochainComplex R (cyclePlus m (Fin n)).fullCells
      (ModuleCat.of R R)).homology i ≃ₗ[R] (BelowPart m n R ((m - 2) / 3) i ×
        TopPart m n R ((m - 2) / 3) i) × LastPart m n R i) := by
  obtain ⟨k, rfl⟩ := h3
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
  have hnk : n * ((3 * k + 1) / 3) = k * n' + 4 * k := by
    rw [show (3 * k + 1) / 3 = k by omega, hn']; ring
  have hd : ∀ t : ℕ, t * (n - 3) = t * n' + t := fun t => by
    rw [hn', show n' + 4 - 3 = n' + 1 by omega]; ring
  have hmono : ∀ {t : ℕ}, t < k → t * n' + n' ≤ k * n' := fun {t} h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  have hK : (3 * k - 1) / 3 = (3 * k - 2) / 3 := by omega
  have hr : lastRank (3 * k) n = 2 ^ n - 3 := ite_eq_left ⟨k, rfl⟩
  have hc : cycleSphereCount (3 * k) n = 2 ^ n := ite_eq_left ⟨k, rfl⟩
  have hD : lastDegree (3 * k) n = k * n' + k := by
    rw [lastDegree, ite_eq_right (by omega), hnk]; omega
  obtain ⟨j, hj⟩ : ∃ j, j + 2 = i + 3 * k := ⟨i + 3 * k - 2, by omega⟩
  obtain ⟨e⟩ := nonempty_homology_fullCells_equiv_coker_prod_ker (R := R) hm hn hj
  obtain ⟨eX⟩ := nonempty_homology_cycleProper_equiv (R := R) hm hn hi hj
  by_cases h₁ : i = k * n' + k + 1
  · -- the restriction in the top degree is surjective
    have hs := surjective_homologyToProper (R := R) (ModuleCat.of R R) (m := 3 * k) (k := k) hn
      rfl (by omega) (N := j) (by rw [show n * k = k * n' + 4 * k by rw [hn']; ring]; omega)
    have : Subsingleton ((cochainComplex R (cycleProper (3 * k) n) (ModuleCat.of R R)).homology j ⧸
        LinearMap.range (homologyToProper R (cyclePlus (3 * k) (Fin n)) (ModuleCat.of R R) j)) :=
      Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hs)
    have := subsingleton_ker_homologyToProper (R := R) hm hn (j := j + 1) (by omega) (by omega)
    have := e.injective.subsingleton
    have : Subsingleton (BelowPart (3 * k) n R ((3 * k - 2) / 3) i) :=
      subsingleton_belowPart fun t _ ht => by
        have := hmono (t := t) (by omega)
        rw [hd]; omega
    have : Subsingleton (TopPart (3 * k) n R ((3 * k - 2) / 3) i) :=
      subsingleton_topPart fun t _ ht => by
        have := hmono (t := t) (by omega)
        rw [hd]; omega
    have : Subsingleton (LastPart (3 * k) n R i) := InDegree.subsingleton (by omega)
    exact nonempty_equiv_of_subsingleton R _ _
  obtain ⟨e₁⟩ := nonempty_coker_homologyToProper_equiv (R := R) hm hn (j := j) (by omega)
    (by omega)
  have : Subsingleton (ResiduePart (3 * k) n R i) := subsingleton_residuePart fun _ => by
    rw [show 3 * k / 3 = k by omega, hd]
    exact h₁
  rw [hK] at eX
  let eY : (cochainComplex R (cycleProper (3 * k) n) (ModuleCat.of R R)).homology j ≃ₗ[R]
      BelowPart (3 * k) n R ((3 * k - 2) / 3) i × TopPart (3 * k) n R ((3 * k - 2) / 3) i :=
    eX ≪≫ₗ (LinearEquiv.refl R _).prodCongr (equivProdOfSubsingleton R _ _).symm
  suffices h : Nonempty (LinearMap.ker (homologyToProper R (cyclePlus (3 * k) (Fin n))
      (ModuleCat.of R R) (j + 1)) ≃ₗ[R] LastPart (3 * k) n R i) by
    obtain ⟨e₂⟩ := h
    exact ⟨e ≪≫ₗ (e₁ ≪≫ₗ eY).prodCongr e₂⟩
  by_cases h₂ : i = k * n' + k
  · -- the kernel of the restriction in the top degree
    have hs := surjective_homologyToProper (R := R) (ModuleCat.of R R) (m := 3 * k) (k := k) hn
      rfl (by omega) (N := j + 1) (by rw [show n * k = k * n' + 4 * k by rw [hn']; ring]; omega)
    obtain ⟨eA⟩ := nonempty_homology_cyclePlus_equiv (R := R) (ModuleCat.of R R) (m := 3 * k)
      (n := n) (j := j + 1) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨eB⟩ := nonempty_homology_cycleProper_equiv (R := R) hm hn (i := i + 1) (j := j + 1)
      (by omega) (by omega)
    have : Subsingleton (BelowPart (3 * k) n R ((3 * k - 1) / 3) (i + 1)) :=
      subsingleton_belowPart fun t _ ht => by
        have := hmono (t := t) (by omega)
        rw [hd]; omega
    have : Subsingleton (TopPart (3 * k) n R ((3 * k - 1) / 3) (i + 1)) :=
      subsingleton_topPart fun t _ ht => by
        have := hmono (t := t) (by omega)
        rw [hd]; omega
    have : Unique (PLift (3 ∣ 3 * k)) := ⟨⟨⟨⟨k, rfl⟩⟩⟩, fun _ => rfl⟩
    let eR : ResiduePart (3 * k) n R (i + 1) ≃ₗ[R] (Fin 3 → R) :=
      LinearEquiv.funUnique (PLift (3 ∣ 3 * k)) R _ ≪≫ₗ
        InDegree.equiv R (by rw [show 3 * k / 3 = k by omega, hd, h₂])
    let eB' := eB ≪≫ₗ (LinearEquiv.prodComm R _ _) ≪≫ₗ (equivProdOfSubsingleton R _ _).symm ≪≫ₗ
      (LinearEquiv.prodComm R _ _) ≪≫ₗ (equivProdOfSubsingleton R _ _).symm ≪≫ₗ eR
    obtain ⟨e₂⟩ := nonempty_ker_equiv_of_surjective (R := R) eA eB' hs
    rw [hc, ← hr] at e₂
    exact ⟨e₂ ≪≫ₗ (InDegree.equiv R (by omega)).symm⟩
  · have := subsingleton_ker_homologyToProper (R := R) hm hn (j := j + 1) (by omega) (by omega)
    have : Subsingleton (LastPart (3 * k) n R i) := InDegree.subsingleton (by omega)
    exact nonempty_equiv_of_subsingleton R _ _

/-- The case `m = 3 k - 1`. -/
theorem nonempty_homology_fullCells_equiv_of_mod_two (hm : 4 ≤ m) (hn : 4 ≤ n) (h3 : m % 3 = 2)
    {i : ℕ} (hi : 1 ≤ i) :
    Nonempty ((ProductComplex.cellCochainComplex R (cyclePlus m (Fin n)).fullCells
      (ModuleCat.of R R)).homology i ≃ₗ[R] (BelowPart m n R ((m - 2) / 3) i ×
        TopPart m n R ((m - 2) / 3) i) × LastPart m n R i) := by
  obtain ⟨k, hk⟩ : ∃ k, m + 1 = 3 * k := ⟨(m + 1) / 3, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
  have hnk : n * ((m + 1) / 3) = k * n' + 4 * k := by
    rw [show (m + 1) / 3 = k by omega, hn']; ring
  have hd : ∀ t : ℕ, t * (n - 3) = t * n' + t := fun t => by
    rw [hn', show n' + 4 - 3 = n' + 1 by omega]; ring
  have hmono : ∀ {t : ℕ}, t < k → t * n' + n' ≤ k * n' := fun {t} h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  have hK : (m - 1) / 3 = (m - 2) / 3 := by omega
  have hr : lastRank m n = 1 := ite_eq_right (by omega)
  have hc : cycleSphereCount m n = 1 := ite_eq_right (by omega)
  have hD : lastDegree m n = k * n' + k + 1 := by
    rw [lastDegree, ite_eq_right (by omega), hnk]; omega
  -- the degree of the cohomology of `Hom₊(C_m, K_n)`
  have hzero : ∀ j, j + 2 = k * n' + k + 2 + m →
      Subsingleton ((cochainComplex R (cycleProper m n) (ModuleCat.of R R)).homology j) := by
    intro j hj
    obtain ⟨eB⟩ := nonempty_homology_cycleProper_equiv (R := R) hm hn (i := k * n' + k + 2)
      (by omega) hj
    have : Subsingleton (BelowPart m n R ((m - 1) / 3) (k * n' + k + 2)) :=
      subsingleton_belowPart fun t _ ht => by
        have := hmono (t := t) (by omega)
        rw [hd]; omega
    have : Subsingleton (TopPart m n R ((m - 1) / 3) (k * n' + k + 2)) :=
      subsingleton_topPart fun t _ ht => by
        have := hmono (t := t) (by omega)
        rw [hd]; omega
    have : Subsingleton (ResiduePart m n R (k * n' + k + 2)) :=
      subsingleton_residuePart fun h => by omega
    exact eB.injective.subsingleton
  obtain ⟨j, hj⟩ : ∃ j, j + 2 = i + m := ⟨i + m - 2, by omega⟩
  obtain ⟨e⟩ := nonempty_homology_fullCells_equiv_coker_prod_ker (R := R) hm hn hj
  obtain ⟨eX⟩ := nonempty_homology_cycleProper_equiv (R := R) hm hn hi hj
  by_cases h₁ : i = k * n' + k + 2
  · have := hzero j (by omega)
    have : Subsingleton ((cochainComplex R (cycleProper m n) (ModuleCat.of R R)).homology j ⧸
        LinearMap.range (homologyToProper R (cyclePlus m (Fin n)) (ModuleCat.of R R) j)) :=
      (Submodule.mkQ_surjective _).subsingleton
    have := subsingleton_ker_homologyToProper (R := R) hm hn (j := j + 1) (by omega) (by omega)
    have := e.injective.subsingleton
    have : Subsingleton (BelowPart m n R ((m - 2) / 3) i) :=
      subsingleton_belowPart fun t _ ht => by
        have := hmono (t := t) (by omega)
        rw [hd]; omega
    have : Subsingleton (TopPart m n R ((m - 2) / 3) i) :=
      subsingleton_topPart fun t _ ht => by
        have := hmono (t := t) (by omega)
        rw [hd]; omega
    have : Subsingleton (LastPart m n R i) := InDegree.subsingleton (by omega)
    exact nonempty_equiv_of_subsingleton R _ _
  obtain ⟨e₁⟩ := nonempty_coker_homologyToProper_equiv (R := R) hm hn (j := j) (by omega)
    (by omega)
  have : Subsingleton (ResiduePart m n R i) := subsingleton_residuePart fun h => by omega
  rw [hK] at eX
  let eY : (cochainComplex R (cycleProper m n) (ModuleCat.of R R)).homology j ≃ₗ[R]
      BelowPart m n R ((m - 2) / 3) i × TopPart m n R ((m - 2) / 3) i :=
    eX ≪≫ₗ (LinearEquiv.refl R _).prodCongr (equivProdOfSubsingleton R _ _).symm
  suffices h : Nonempty (LinearMap.ker (homologyToProper R (cyclePlus m (Fin n))
      (ModuleCat.of R R) (j + 1)) ≃ₗ[R] LastPart m n R i) by
    obtain ⟨e₂⟩ := h
    exact ⟨e ≪≫ₗ (e₁ ≪≫ₗ eY).prodCongr e₂⟩
  by_cases h₂ : i = k * n' + k + 1
  · have := hzero (j + 1) (by omega)
    obtain ⟨eA⟩ := nonempty_homology_cyclePlus_equiv (R := R) (ModuleCat.of R R) (m := m)
      (n := n) (j := j + 1) (by omega) (by omega) (by omega) (by omega)
    rw [hc] at eA
    exact ⟨LinearEquiv.ofEq _ ⊤ (eq_top_iff.2 fun x _ => Subsingleton.elim _ _) ≪≫ₗ
      Submodule.topEquiv ≪≫ₗ eA ≪≫ₗ LinearEquiv.funCongrLeft R R (finCongr hr) ≪≫ₗ
        (InDegree.equiv R (by omega)).symm⟩
  · have := subsingleton_ker_homologyToProper (R := R) hm hn (j := j + 1) (by omega) (by omega)
    have : Subsingleton (LastPart m n R i) := InDegree.subsingleton (by omega)
    exact nonempty_equiv_of_subsingleton R _ _

/-- The case `m = 3 k + 1`. -/
theorem nonempty_homology_fullCells_equiv_of_mod_one (hm : 4 ≤ m) (hn : 4 ≤ n) (h3 : m % 3 = 1)
    {i : ℕ} (hi : 1 ≤ i) :
    Nonempty ((ProductComplex.cellCochainComplex R (cyclePlus m (Fin n)).fullCells
      (ModuleCat.of R R)).homology i ≃ₗ[R] (BelowPart m n R ((m - 2) / 3) i ×
        TopPart m n R ((m - 2) / 3) i) × LastPart m n R i) := by
  obtain ⟨K, hk⟩ : ∃ K, m = 3 * (K + 1) + 1 := ⟨(m - 2) / 3, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
  have hnk : n * ((m + 1) / 3) = (K + 1) * n' + 4 * (K + 1) := by
    rw [show (m + 1) / 3 = K + 1 by omega, hn']; ring
  have hd : ∀ t : ℕ, t * (n - 3) = t * n' + t := fun t => by
    rw [hn', show n' + 4 - 3 = n' + 1 by omega]; ring
  have hmono : ∀ {t : ℕ}, t < K + 1 → t * n' + n' ≤ (K + 1) * n' := fun {t} h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  have hK : (m - 1) / 3 = K + 1 := by omega
  have hK' : (m - 2) / 3 = K := by omega
  have hr : lastRank m n = 1 := ite_eq_right (by omega)
  have hc : cycleSphereCount m n = 1 := ite_eq_right (by omega)
  have hD : lastDegree m n = (K + 1) * n' + (K + 1) + 1 := by
    rw [lastDegree, ite_eq_left h3, hnk]; omega
  have hδ := signDefect_eq_zero_of_mod (n := n) (R := R) hk
  obtain ⟨j, hj⟩ : ∃ j, j + 2 = i + m := ⟨i + m - 2, by omega⟩
  obtain ⟨e⟩ := nonempty_homology_fullCells_equiv_coker_prod_ker (R := R) hm hn hj
  obtain ⟨eX⟩ := nonempty_homology_cycleProper_equiv (R := R) hm hn hi hj
  have := subsingleton_ker_homologyToProper_of_mod (R := R) hm hn h3 (j + 1)
  have : Subsingleton (ResiduePart m n R i) := subsingleton_residuePart fun h => by omega
  rw [hK] at eX
  rw [hK']
  let e' := e ≪≫ₗ (equivProdOfSubsingleton R _ _).symm
  by_cases h₁ : i = (K + 1) * n' + (K + 1)
  · -- the restriction in the top degree is the inclusion of a direct summand
    have : Subsingleton (BelowPart m n R K i) := subsingleton_belowPart fun t _ ht => by
      have := hmono (t := t) (by omega)
      rw [hd]; omega
    have : Subsingleton (LastPart m n R i) := InDegree.subsingleton (by omega)
    have : Subsingleton (InDegree (ModuleCat.of R R ⧸
        LinearMap.range (signDefect m n R (ModuleCat.of R R) (K + 1)))
          ((K + 1) * (n - 3) + 1) i) := InDegree.subsingleton (by rw [hd]; omega)
    obtain ⟨e₁⟩ := nonempty_ker_signDefect_equiv hδ
    let e₂ : BelowPart m n R (K + 1) i ≃ₗ[R] R :=
      belowPartSucc m n R K i ≪≫ₗ LinearEquiv.prodComm R _ _ ≪≫ₗ
        (equivProdOfSubsingleton R _ _).symm ≪≫ₗ InDegree.equiv R (by rw [hd]; omega) ≪≫ₗ e₁
    let e₃ : TopPart m n R (K + 1) i ≃ₗ[R] TopPart m n R K i :=
      topPartSucc m n R K i ≪≫ₗ (equivProdOfSubsingleton R _ _).symm
    let eB := eX ≪≫ₗ e₂.prodCongr ((equivProdOfSubsingleton R _ _).symm ≪≫ₗ e₃)
    obtain ⟨eA⟩ := nonempty_homology_cyclePlus_equiv (R := R) (ModuleCat.of R R) (m := m)
      (n := n) (j := j) (by omega) (by omega) (by omega) (by omega)
    rw [hc] at eA
    have : NeZero n := ⟨by omega⟩
    obtain ⟨g, hg⟩ := exists_leftInverse_homologyToProper (n := n) (R := R) hk (by omega)
      (ModuleCat.of R R) j
    obtain ⟨e₄⟩ := nonempty_coker_equiv_of_leftInverse (R := R)
      (eA ≪≫ₗ LinearEquiv.funUnique (Fin 1) R R) eB (topPart_torsion_or hn K i) hg
    exact ⟨e' ≪≫ₗ e₄ ≪≫ₗ equivProdOfSubsingleton R _ _ ≪≫ₗ LinearEquiv.prodComm R _ _ ≪≫ₗ
      equivProdOfSubsingleton R _ _⟩
  · obtain ⟨e₁⟩ := nonempty_coker_homologyToProper_equiv (R := R) hm hn (j := j) (by omega)
      (by omega)
    have : Subsingleton (InDegree (LinearMap.ker (signDefect m n R (ModuleCat.of R R) (K + 1)))
        ((K + 1) * (n - 3)) i) := InDegree.subsingleton (by rw [hd]; omega)
    obtain ⟨e₂⟩ := nonempty_coker_signDefect_equiv hδ
    have e₃ : InDegree (ModuleCat.of R R ⧸
        LinearMap.range (signDefect m n R (ModuleCat.of R R) (K + 1)))
          ((K + 1) * (n - 3) + 1) i ≃ₗ[R] LastPart m n R i := by
      have hdeg : (K + 1) * (n - 3) + 1 = lastDegree m n := by rw [hD, hd]
      rw [hdeg]
      exact InDegree.congr R (e₂ ≪≫ₗ (LinearEquiv.funUnique (Fin 1) R R).symm ≪≫ₗ
        LinearEquiv.funCongrLeft R R (finCongr hr))
    exact ⟨e' ≪≫ₗ e₁ ≪≫ₗ eX ≪≫ₗ
      (belowPartSucc m n R K i ≪≫ₗ (equivProdOfSubsingleton R _ _).symm).prodCongr
        ((equivProdOfSubsingleton R _ _).symm ≪≫ₗ topPartSucc m n R K i ≪≫ₗ
          (LinearEquiv.refl R _).prodCongr e₃) ≪≫ₗ (LinearEquiv.prodAssoc R _ _ _).symm⟩

/-- **The cohomology of `Hom(C_m, K_n)` in positive degrees**, for `m, n ≥ 4` and a principal ideal
domain `R`: for `i ≥ 1` it is the part of degree `i` of the product of the modules `ker δ_t` in the
degree `t (n - 3)` and `coker δ_t` in the degree `t (n - 3) + 1`, `1 ≤ t ≤ (m - 2) / 3`, and of the
free module of rank `lastRank m n` in the degree `lastDegree m n`. -/
theorem nonempty_homology_fullCells_equiv (hm : 4 ≤ m) (hn : 4 ≤ n) {i : ℕ} (hi : 1 ≤ i) :
    Nonempty ((ProductComplex.cellCochainComplex R (cyclePlus m (Fin n)).fullCells
      (ModuleCat.of R R)).homology i ≃ₗ[R] (BelowPart m n R ((m - 2) / 3) i ×
        TopPart m n R ((m - 2) / 3) i) × LastPart m n R i) := by
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h with h | h | h
  · exact nonempty_homology_fullCells_equiv_of_dvd hm hn (Nat.dvd_of_mod_eq_zero h) hi
  · exact nonempty_homology_fullCells_equiv_of_mod_one hm hn h hi
  · exact nonempty_homology_fullCells_equiv_of_mod_two hm hn h hi

end TopComb.JoinComplex
