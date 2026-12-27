module

public import TopComb.ConvexEquipartitions.BoundaryOrbits
public import TopComb.ConvexEquipartitions.ModelMapDimension
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# The suspension of the complex of cells

`SuspCell d n` consists of the cells and two poles, which are fixed by all permutations, and
`suspComplex d n` is the unreduced suspension of the complex of cells: a face is a chain of cells
together with at most one pole.

* `suspComplex_nonempty`, `suspComplex_down`, `suspComplex_inv`: a complex that is invariant under
  the permutations; `eq_one_of_mem_suspComplex`: the action is free on the faces that are not a
  pole; `smul_eq_of_mem_suspComplex`: a face meets every orbit in at most one vertex;
  `card_le_of_mem_suspComplex`: the number of the vertices of a face;
* `suspCoeff`: the cone with the pole `false` over the chain of the maximal chains above
  `baseCell c n`, minus the cone with the pole `true`;
* `dvd_sum_suspCoeff_mul_cobdry`: **the pairing of this chain with the coboundary of an equivariant
  cochain is divisible by `p`** if `n` is a power of the prime `p`.

The suspended form applies to equivariant maps that are prescribed at two ends, and to targets of
dimension at least two in all cases.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of
  pieces*, Adv. Math. (2026), arXiv:1804.03057.
-/

noncomputable section

open Finset TopComb.TopObstruction

namespace TopComb.ConvexEquipartitions

/-- The vertices of the suspension of the complex of cells: the cells and two poles. -/
inductive SuspCell (d n : ℕ) : Type
  | cell (u : Cell d n) : SuspCell d n
  | pole (s : Bool) : SuspCell d n

namespace SuspCell

variable {d n : ℕ}

/-- A vertex of the suspension is a cell or a pole. -/
def equivSum (d n : ℕ) : SuspCell d n ≃ Cell d n ⊕ Bool where
  toFun
    | cell u => .inl u
    | pole s => .inr s
  invFun
    | .inl u => cell u
    | .inr s => pole s
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype (SuspCell d n) := Fintype.ofEquiv _ (equivSum d n).symm

instance : DecidableEq (SuspCell d n) := Classical.decEq _

theorem sum_eq {M : Type*} [AddCommMonoid M] (F : SuspCell d n → M) :
    ∑ x, F x = ∑ u, F (cell u) + ∑ s, F (pole s) := by
  rw [← (equivSum d n).symm.sum_comp, Fintype.sum_sum_type]
  rfl

/-- The permutations act on the cells and fix the poles. -/
instance : MulAction (Equiv.Perm (Fin n)) (SuspCell d n) where
  smul g x := match x with
    | cell u => cell (g • u)
    | pole s => pole s
  one_smul x := by cases x <;> rfl
  mul_smul g h x := by cases x <;> rfl

@[simp] theorem smul_cell (g : Equiv.Perm (Fin n)) (u : Cell d n) : g • cell u = cell (g • u) := rfl

@[simp] theorem smul_pole (g : Equiv.Perm (Fin n)) (s : Bool) :
    g • (pole s : SuspCell d n) = pole s := rfl

end SuspCell

open SuspCell

variable {c d n m : ℕ}

/-! ### The complex -/

/-- **The suspension of the complex of cells**: the faces are the nonempty sets of a chain of cells
and at most one pole. -/
def suspComplex (d n : ℕ) : Set (Finset (SuspCell d n)) :=
  {σ | σ.Nonempty ∧ (∀ u v, cell u ∈ σ → cell v ∈ σ → u ≤ v ∨ v ≤ u) ∧
    ∀ s t, pole s ∈ σ → pole t ∈ σ → s = t}

/-- The two poles as a complex. -/
def poleComplex (d n : ℕ) : Set (Finset (SuspCell d n)) := {σ | ∃ s, σ = {pole s}}

theorem suspComplex_nonempty {σ : Finset (SuspCell d n)} (hσ : σ ∈ suspComplex d n) :
    σ.Nonempty := hσ.1

theorem suspComplex_down {σ σ' : Finset (SuspCell d n)} (hσ : σ ∈ suspComplex d n) (h : σ' ⊆ σ)
    (hne : σ'.Nonempty) : σ' ∈ suspComplex d n :=
  ⟨hne, fun u v hu hv => hσ.2.1 u v (h hu) (h hv), fun s t hs ht => hσ.2.2 s t (h hs) (h ht)⟩

theorem suspComplex_inv (g : Equiv.Perm (Fin n)) {σ : Finset (SuspCell d n)}
    (hσ : σ ∈ suspComplex d n) : AKS.fAct g σ ∈ suspComplex d n := by
  refine ⟨by simpa [AKS.fAct] using hσ.1, fun u v hu hv => ?_, fun s t hs ht => ?_⟩
  · rw [AKS.mem_fAct] at hu hv
    exact (hσ.2.1 _ _ hu hv).imp (ConfigurationCell.smul_le_smul_iff g⁻¹).1
      (ConfigurationCell.smul_le_smul_iff g⁻¹).1
  · rw [AKS.mem_fAct] at hs ht
    exact hσ.2.2 s t hs ht

theorem poleComplex_subset : poleComplex d n ⊆ suspComplex d n := by
  rintro _ ⟨s, rfl⟩
  refine ⟨singleton_nonempty _, fun u v hu => ?_, fun t t' ht ht' => ?_⟩
  · simp at hu
  · rw [mem_singleton, pole.injEq] at ht ht'
    exact ht.trans ht'.symm

theorem poleComplex_down {σ σ' : Finset (SuspCell d n)} (hσ : σ ∈ poleComplex d n) (h : σ' ⊆ σ)
    (hne : σ'.Nonempty) : σ' ∈ poleComplex d n := by
  obtain ⟨s, rfl⟩ := hσ
  exact ⟨s, (Finset.subset_singleton_iff.1 h).resolve_left hne.ne_empty⟩

theorem poleComplex_inv (g : Equiv.Perm (Fin n)) {σ : Finset (SuspCell d n)}
    (hσ : σ ∈ poleComplex d n) : AKS.fAct g σ ∈ poleComplex d n := by
  obtain ⟨s, rfl⟩ := hσ
  exact ⟨s, by simp [AKS.fAct]⟩

/-- A face of the suspension meets every orbit in at most one vertex. -/
theorem smul_eq_of_mem_suspComplex {σ : Finset (SuspCell d n)} (hσ : σ ∈ suspComplex d n)
    {x : SuspCell d n} (hx : x ∈ σ) {g : Equiv.Perm (Fin n)} (hg : g • x ∈ σ) : g • x = x := by
  cases x with
  | pole s => rfl
  | cell u =>
    rw [smul_cell] at hg ⊢
    rcases hσ.2.1 _ _ hg hx with h | h
    · rw [ConfigurationCell.smul_eq_of_le h]
    · have h1 : g⁻¹ • u ≤ u := by simpa using ConfigurationCell.smul_le_smul g⁻¹ h
      have h2 := ConfigurationCell.smul_eq_of_le h1
      rw [inv_smul_eq_iff] at h2
      rw [← h2]

/-- **The action is free on the faces that are not a pole.** -/
theorem eq_one_of_mem_suspComplex {σ : Finset (SuspCell d n)} (hσ : σ ∈ suspComplex d n)
    (hσ' : σ ∉ poleComplex d n) {g : Equiv.Perm (Fin n)} (hg : AKS.fAct g σ = σ) : g = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, cell u ∈ σ := by
    by_contra! h
    obtain ⟨x, hx⟩ := hσ.1
    cases x with
    | cell u => exact h u hx
    | pole s =>
      refine hσ' ⟨s, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
      cases y with
      | cell u => exact absurd hy (h u)
      | pole t => rw [hσ.2.2 t s hy hx]
  have h1 : g⁻¹ • cell u ∈ σ := by rwa [← AKS.mem_fAct, hg]
  have h2 := smul_eq_of_mem_suspComplex hσ hu h1
  rw [smul_cell, cell.injEq] at h2
  exact inv_eq_one.1 (ConfigurationCell.smul_eq_self_iff.1 h2)

/-- A face of the suspension has at most `(n - 1) (d - 1) + 2` vertices. -/
theorem card_le_of_mem_suspComplex {σ : Finset (SuspCell d n)} (hσ : σ ∈ suspComplex d n) :
    σ.card ≤ (n - 1) * (d - 1) + 2 := by
  classical
  let A : Finset (Cell d n) := univ.filter fun u => cell u ∈ σ
  let B : Finset Bool := univ.filter fun s => (pole s : SuspCell d n) ∈ σ
  have h1 : σ = A.image cell ∪ B.image pole := by
    ext x
    cases x <;> simp [A, B]
  have hA : A.card ≤ (n - 1) * (d - 1) + 1 := by
    rcases A.eq_empty_or_nonempty with h | h
    · simp [h]
    · refine card_le_of_mem_cellComplex ⟨h, fun u hu v hv _ => ?_⟩
      exact hσ.2.1 u v (by simpa [A] using hu) (by simpa [A] using hv)
  have hB : B.card ≤ 1 := Finset.card_le_one.2 fun s hs t ht =>
    hσ.2.2 s t (by simpa [B] using hs) (by simpa [B] using ht)
  have h2 : (A.image (cell : Cell d n → SuspCell d n)).card ≤ A.card := card_image_le
  have h3 : (B.image (pole : Bool → SuspCell d n)).card ≤ B.card := card_image_le
  have h4 := card_union_le (A.image (cell : Cell d n → SuspCell d n)) (B.image pole)
  rw [← h1] at h4
  omega

/-! ### The suspended chain -/

/-- The tuple of a pole followed by cells. -/
def suspTuple {k : ℕ} (s : Bool) (f : Fin k → Cell d n) : Fin (k + 1) → SuspCell d n :=
  Fin.cons (pole s) fun i => cell (f i)

@[simp] theorem suspTuple_zero {k : ℕ} (s : Bool) (f : Fin k → Cell d n) :
    suspTuple s f 0 = pole s := rfl

@[simp] theorem suspTuple_succ {k : ℕ} (s : Bool) (f : Fin k → Cell d n) (i : Fin k) :
    suspTuple s f i.succ = cell (f i) := rfl

theorem faceTuple_suspTuple {k : ℕ} (s : Bool) {f : Fin k → Cell d n} (hf : StrictMono f) :
    FaceTuple (suspComplex d n) (suspTuple s f) := by
  classical
  refine ⟨Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => by simp at hi,
    fun i j hij => hf.injective (cell.inj hij)⟩, univ.image (suspTuple s f),
    ⟨⟨_, mem_image_of_mem _ (mem_univ 0)⟩, fun u v hu hv => ?_, fun t t' ht ht' => ?_⟩,
    fun i => mem_image_of_mem _ (mem_univ i)⟩
  · have key : ∀ u, cell u ∈ univ.image (suspTuple s f) → ∃ i, f i = u := by
      intro u hu
      obtain ⟨i, -, hi⟩ := mem_image.1 hu
      cases i using Fin.cases with
      | zero => simp at hi
      | succ i => exact ⟨i, cell.inj hi⟩
    obtain ⟨i, rfl⟩ := key u hu
    obtain ⟨j, rfl⟩ := key v hv
    exact (le_total i j).imp (fun h => hf.monotone h) (fun h => hf.monotone h)
  · have key : ∀ t, pole t ∈ univ.image (suspTuple s f) → t = s := by
      intro t ht
      obtain ⟨i, -, hi⟩ := mem_image.1 ht
      cases i using Fin.cases with
      | zero => exact (pole.inj hi).symm
      | succ i => simp at hi
    exact (key t ht).trans (key t' ht').symm

/-- The coboundary on a tuple that begins with a pole. -/
theorem cobdry_suspTuple {k : ℕ} (e : (Fin (k + 2) → SuspCell d n) → ℤ) (s : Bool)
    (f : Fin (k + 2) → Cell d n) : cobdry e (suspTuple s f) =
      e (fun i => cell (f i)) - cobdry (fun g => e (suspTuple s g)) f := by
  rw [cobdry, Fin.sum_univ_succ, cobdry, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h : suspTuple s f ∘ j.succ.succAbove = suspTuple s (f ∘ j.succAbove) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp
    rw [h, Fin.val_succ, pow_succ]
    ring

open scoped Classical in
/-- **The suspended chain**: the cone with the pole `false` over the chain of the maximal chains
above `baseCell c n`, minus the cone with the pole `true`. -/
def suspCoeff (b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c))
    (x : Fin (m + 3) → SuspCell (c + 1) n) : ℤ :=
  ∑ f : Fin (m + 2) → Cell (c + 1) n, topCoeff b (baseCell c n) cellValue f *
    ((if suspTuple false f = x then 1 else 0) - if suspTuple true f = x then 1 else 0)

theorem sum_suspCoeff_mul (b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c))
    (F : (Fin (m + 3) → SuspCell (c + 1) n) → ℤ) : ∑ x, suspCoeff b x * F x =
      ∑ f : Fin (m + 2) → Cell (c + 1) n, topCoeff b (baseCell c n) cellValue f *
        (F (suspTuple false f) - F (suspTuple true f)) := by
  classical
  simp only [suspCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true]

/-- The suspended chain is a combination of faces of the suspension. -/
theorem faceTuple_of_suspCoeff_ne_zero {b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c)}
    {x : Fin (m + 3) → SuspCell (c + 1) n} (hx : suspCoeff b x ≠ 0) :
    FaceTuple (suspComplex (c + 1) n) x := by
  classical
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have h1 : StrictMono f := by
    by_contra h
    exact hf (by rw [topCoeff, ite_eq_right fun h' => h h'.1, zero_mul])
  by_cases h2 : suspTuple false f = x
  · exact h2 ▸ faceTuple_suspTuple _ h1
  by_cases h3 : suspTuple true f = x
  · exact h3 ▸ faceTuple_suspTuple _ h1
  · exact absurd (by simp [h2, h3]) hf

/-- **The pairing of the suspended chain with an equivariant coboundary is divisible by `p`** if the
number `n` of the points is a power of the prime `p`. The character `χ` is the sign of the
determinant of the permutations on `W_n^{⊕c}`. -/
theorem dvd_sum_suspCoeff_mul_cobdry {p k : ℕ} (hp : p.Prime) (hn : n = p ^ k)
    (b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c)) {χ : Equiv.Perm (Fin n) →* ℤˣ}
    (hχ : χ = chiDet (AKS.wsubRep (r := n) (d := c)))
    {e : (Fin (m + 2) → SuspCell (c + 1) n) → ℤ} (he : IsEqv ⊤ χ e) :
    (p : ℤ) ∣ ∑ x, suspCoeff b x * cobdry e x := by
  have h1 : ∀ s, IsEqv ⊤ (chiDet (AKS.wsubRep (r := n) (d := c)))
      fun f : Fin (m + 1) → Cell (c + 1) n => e (suspTuple s f) := by
    intro s g hg f
    rw [← hχ, ← he g hg]
    refine congrArg e (funext fun i => ?_)
    cases i using Fin.cases <;> rfl
  have h2 := dvd_sum_topCoeff_mul_cobdry hp hn b (h1 true)
  have h3 := dvd_sum_topCoeff_mul_cobdry hp hn b (h1 false)
  rw [sum_suspCoeff_mul]
  convert h2.sub h3 using 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [cobdry_suspTuple, cobdry_suspTuple]
  ring

/-- If `V` is the sum of `W_n^{⊕c}` and a trivial line, the determinants of the permutations on `V`
and on `W_n^{⊕c}` have the same signs. -/
theorem chiDet_eq_of_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : Equiv.Perm (Fin n) →* (V ≃L[ℝ] V)) (T : (Wsub n c × ℝ) ≃ₗ[ℝ] V)
    (hT : ∀ g w t, ρ g (T (w, t)) = T (AKS.wsubRep g w, t)) :
    chiDet ρ = chiDet (AKS.wsubRep (r := n) (d := c)) := by
  ext g
  rw [coe_chiDet, coe_chiDet]
  have h : ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V) = (T : (Wsub n c × ℝ) →ₗ[ℝ] V) ∘ₗ
      (LinearMap.prodMap ((AKS.wsubRep (r := n) (d := c) g : Wsub n c →L[ℝ] Wsub n c) :
        Wsub n c →ₗ[ℝ] Wsub n c)
        LinearMap.id) ∘ₗ (T.symm : V →ₗ[ℝ] (Wsub n c × ℝ)) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨⟨w, t⟩, rfl⟩ := T.surjective v
    simpa using hT g w t
  rw [h, LinearMap.det_conj]
  erw [LinearMap.det_prodMap]
  rw [LinearMap.det_id, mul_one]

end TopComb.ConvexEquipartitions
