module

public import TopComb.ShatterHelly.AlgBasic
public import TopComb.ShatterHelly.AlgExplicit

/-!
# The graded complex of a diagram

A diagram `V` of subcomplexes gives a complex that is graded by the exponent vectors
`a : Fin n → ℕ`. The component at `a` is the value of `V` at the support of `a`, and a variable
maps the component at `a + e_i` to that at `a`. This is the graded dual of the squarefree module
of the diagram of cochain complexes. The component at `a` is replaced by zero if the support of
`a` does not belong to a given convex family `𝒮` of sets of labels. The complex of the diagram
itself is that for the family of all nonempty sets.

If the forms `ℓ 0, …, ℓ (t - 1)` span all linear forms in the variables of each set with at most
`t` elements, and if `V` is zero at the sets with more than `t` elements, then the homology of the
Koszul complex vanishes in the internal degrees greater than `t` (`acyclic_kos_internal_gt`).
-/

@[expose] public section

open Finset

namespace TopComb.ShatterHelly

open TopComb.AlgebraicHelly TopComb.AlgebraicHelly.SubchainDiagram

universe u v

variable {K : Type u} [Field K] {n : ℕ}
variable {E : ℕ → Type v} [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
variable {bd : ∀ q, E (q + 1) →ₗ[K] E q}

/-- The support of an exponent vector. -/
def msupp (a : Fin n → ℕ) : Finset (Fin n) := univ.filter fun i => a i ≠ 0

@[simp] theorem mem_msupp {a : Fin n → ℕ} {i : Fin n} : i ∈ msupp a ↔ a i ≠ 0 := by
  simp [msupp]

theorem msupp_add_single (a : Fin n → ℕ) (i : Fin n) :
    msupp (a + Pi.single i 1) = insert i (msupp a) := by
  ext k
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem msupp_subset_add (a : Fin n → ℕ) (i : Fin n) :
    msupp a ⊆ msupp (a + Pi.single i 1) := by
  rw [msupp_add_single]
  exact subset_insert _ _

theorem sum_add_single (a : Fin n → ℕ) (i : Fin n) :
    ∑ k, (a + Pi.single i 1 : Fin n → ℕ) k = ∑ k, a k + 1 := by
  simp [sum_add_distrib]

/-- The elements of homological degree `h` and internal degree `j` in the complex of a diagram,
restricted to the family `𝒮` of supports. -/
def baseG (V : Diagram n bd) (𝒮 : Set (Finset (Fin n))) (h j : ℤ) :
    Submodule K ((Fin n → ℕ) → ∀ q, E q) where
  carrier := {f | ∀ a q, f a q ∈ V.V (msupp a) q ∧
    (f a q ≠ 0 → (q : ℤ) = h ∧ ((∑ i, a i : ℕ) : ℤ) = j ∧ msupp a ∈ 𝒮)}
  zero_mem' a q := ⟨zero_mem _, fun h => (h rfl).elim⟩
  add_mem' {f g} hf hg a q := by
    refine ⟨add_mem (hf a q).1 (hg a q).1, fun h => ?_⟩
    by_cases h1 : f a q = 0
    · exact (hg a q).2 fun h2 => h (by simp [h1, h2])
    · exact (hf a q).2 h1
  smul_mem' c f hf a q :=
    ⟨Submodule.smul_mem _ _ (hf a q).1, fun h => (hf a q).2 fun h1 => h (by simp [h1])⟩

theorem mem_baseG {V : Diagram n bd} {𝒮 : Set (Finset (Fin n))} {h j : ℤ}
    {f : (Fin n → ℕ) → ∀ q, E q} : f ∈ baseG V 𝒮 h j ↔ ∀ a q, f a q ∈ V.V (msupp a) q ∧
    (f a q ≠ 0 → (q : ℤ) = h ∧ ((∑ i, a i : ℕ) : ℤ) = j ∧ msupp a ∈ 𝒮) := Iff.rfl

theorem eq_zero_of_mem_baseG {V : Diagram n bd} {𝒮 : Set (Finset (Fin n))} {h j : ℤ}
    {f : (Fin n → ℕ) → ∀ q, E q} (hf : f ∈ baseG V 𝒮 h j) {a : Fin n → ℕ} (q : ℕ)
    (ha : msupp a ∉ 𝒮) : f a q = 0 := by
  by_contra h1
  exact ha ((hf a q).2 h1).2.2

/-- The differential of the complex of a diagram. -/
def baseD (n : ℕ) (bd : ∀ q, E (q + 1) →ₗ[K] E q) :
    ((Fin n → ℕ) → ∀ q, E q) →ₗ[K] (Fin n → ℕ) → ∀ q, E q :=
  LinearMap.pi fun a => LinearMap.pi fun q =>
    (bd q).comp ((LinearMap.proj (q + 1)).comp (LinearMap.proj a))

@[simp] theorem baseD_apply (f : (Fin n → ℕ) → ∀ q, E q) (a : Fin n → ℕ) (q : ℕ) :
    baseD n bd f a q = bd q (f a (q + 1)) := rfl

open Classical in
/-- The action of the linear form with the coefficients `c`. -/
noncomputable def baseAct (E : ℕ → Type v) [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
    (𝒮 : Set (Finset (Fin n))) :
    (Fin n → K) →ₗ[K] ((Fin n → ℕ) → ∀ q, E q) →ₗ[K] (Fin n → ℕ) → ∀ q, E q :=
  LinearMap.mk₂ K (fun c f a q => if msupp a ∈ 𝒮 then ∑ i, c i • f (a + Pi.single i 1) q else 0)
    (fun c c' f => by
      funext a q
      simp only [Pi.add_apply]
      split_ifs <;> simp [add_smul, sum_add_distrib])
    (fun r c f => by
      funext a q
      simp only [Pi.smul_apply]
      split_ifs <;> simp [mul_smul, smul_sum])
    (fun c f f' => by
      funext a q
      simp only [Pi.add_apply]
      split_ifs <;> simp [sum_add_distrib])
    (fun r c f => by
      funext a q
      simp only [Pi.smul_apply]
      split_ifs <;> simp [smul_sum, smul_comm r])

open Classical in
theorem baseAct_apply (𝒮 : Set (Finset (Fin n))) (c : Fin n → K)
    (f : (Fin n → ℕ) → ∀ q, E q) (a : Fin n → ℕ) (q : ℕ) :
    baseAct E 𝒮 c f a q =
      if msupp a ∈ 𝒮 then ∑ i, c i • f (a + Pi.single i 1) q else 0 := rfl

theorem baseAct_of_mem {𝒮 : Set (Finset (Fin n))} (c : Fin n → K)
    (f : (Fin n → ℕ) → ∀ q, E q) {a : Fin n → ℕ} (q : ℕ) (ha : msupp a ∈ 𝒮) :
    baseAct E 𝒮 c f a q = ∑ i, c i • f (a + Pi.single i 1) q := by
  rw [baseAct_apply, ite_eq_left ha]

theorem baseAct_of_notMem {𝒮 : Set (Finset (Fin n))} (c : Fin n → K)
    (f : (Fin n → ℕ) → ∀ q, E q) {a : Fin n → ℕ} (q : ℕ) (ha : msupp a ∉ 𝒮) :
    baseAct E 𝒮 c f a q = 0 := by
  rw [baseAct_apply, ite_eq_right ha]

theorem baseAct_baseAct {V : Diagram n bd} {𝒮 : Set (Finset (Fin n))} (h𝒮 : 𝒮.OrdConnected)
    {h j : ℤ} {f : (Fin n → ℕ) → ∀ q, E q} (hf : f ∈ baseG V 𝒮 h j) (c c' : Fin n → K)
    {a : Fin n → ℕ} (q : ℕ) (ha : msupp a ∈ 𝒮) :
    baseAct E 𝒮 c (baseAct E 𝒮 c' f) a q =
      ∑ i, ∑ k, (c i * c' k) • f (a + Pi.single i 1 + Pi.single k 1) q := by
  rw [baseAct_of_mem _ _ _ ha]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : msupp (a + Pi.single i 1) ∈ 𝒮
  · rw [baseAct_of_mem _ _ _ h1, smul_sum]
    exact sum_congr rfl fun k _ => smul_smul _ _ _
  · rw [baseAct_of_notMem _ _ _ h1, smul_zero]
    refine (sum_eq_zero fun k _ => ?_).symm
    rw [eq_zero_of_mem_baseG hf q fun h2 => h1
      (h𝒮.out ha h2 ⟨msupp_subset_add _ _, msupp_subset_add _ _⟩), smul_zero]

/-- The graded complex of a diagram, restricted to a convex family of supports. -/
noncomputable def base (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (V : Diagram n bd)
    (𝒮 : Set (Finset (Fin n))) (h𝒮 : 𝒮.OrdConnected) :
    GradedComplex.{u, v, u} K (Fin n → K) where
  carrier := (Fin n → ℕ) → ∀ q, E q
  G := baseG V 𝒮
  D := baseD n bd
  act := baseAct E 𝒮
  D_mem := by
    intro h j f hf a q
    refine ⟨V.boundary _ _ (Submodule.mem_map_of_mem (hf a (q + 1)).1), fun h1 => ?_⟩
    have := (hf a (q + 1)).2 fun h2 => h1 (by rw [baseD_apply, h2, map_zero])
    exact ⟨by omega, this.2⟩
  act_mem := by
    intro h j f c hf a q
    by_cases ha : msupp a ∈ 𝒮
    · rw [baseAct_of_mem _ _ _ ha]
      refine ⟨sum_mem fun i _ => Submodule.smul_mem _ _
        (V.antitone (msupp_subset_add a i) q (hf _ q).1), fun h1 => ?_⟩
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h1
      have := (hf _ q).2 fun h2 => hi (by rw [h2, smul_zero])
      rw [sum_add_single] at this
      push_cast at this ⊢
      exact ⟨this.1, by omega, ha⟩
    · rw [baseAct_of_notMem _ _ _ ha]
      exact ⟨zero_mem _, fun h => (h rfl).elim⟩
  D_D := by
    intro h j f hf
    funext a q
    exact hbd _ _
  act_D := by
    intro h j f c hf
    funext a q
    by_cases ha : msupp a ∈ 𝒮
    · rw [baseD_apply, baseAct_of_mem _ _ _ ha, baseAct_of_mem _ _ _ ha, map_sum]
      simp
    · rw [baseD_apply, baseAct_of_notMem _ _ _ ha, baseAct_of_notMem _ _ _ ha, map_zero]
  act_act := by
    intro h j f c c' hf
    funext a q
    by_cases ha : msupp a ∈ 𝒮
    · rw [baseAct_baseAct h𝒮 hf _ _ _ ha, baseAct_baseAct h𝒮 hf _ _ _ ha, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rw [mul_comm, add_right_comm]
    · rw [baseAct_of_notMem _ _ _ ha, baseAct_of_notMem _ _ _ ha]

/-- The `k`th variable as a linear form, zero if `k` is not less than `n`. -/
def varForm (K : Type u) [Field K] (n : ℕ) (k : ℕ) : Fin n → K :=
  fun i => if (i : ℕ) = k then 1 else 0

theorem baseAct_varForm {𝒮 : Set (Finset (Fin n))} (i : Fin n)
    (f : (Fin n → ℕ) → ∀ q, E q) {a : Fin n → ℕ} (q : ℕ) (ha : msupp a ∈ 𝒮) :
    baseAct E 𝒮 (varForm K n i) f a q = f (a + Pi.single i 1) q := by
  rw [baseAct_of_mem _ _ _ ha, sum_eq_single i]
  · simp [varForm]
  · intro k _ hk
    simp [varForm, Fin.val_inj, hk]
  · simp

section Exact

variable (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (V : Diagram n bd)

theorem ordConnected_diff_singleton {𝒮 : Set (Finset (Fin n))} (h𝒮 : 𝒮.OrdConnected)
    {S : Finset (Fin n)} (hS : Maximal (· ∈ 𝒮) S) : (𝒮 \ {S}).OrdConnected := by
  refine ⟨fun A hA B hB C hC => ⟨h𝒮.out hA.1 hB.1 hC, ?_⟩⟩
  rintro rfl
  exact hB.2 (hS.eq_of_le hB.1 hC.2).symm

open Classical in
/-- The part of a family with the support `S`. -/
noncomputable def restrictTo (E : ℕ → Type v) [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
    (S : Finset (Fin n)) : ((Fin n → ℕ) → ∀ q, E q) →ₗ[K] (Fin n → ℕ) → ∀ q, E q :=
  LinearMap.pi fun a => if msupp a = S then LinearMap.proj a else 0

theorem restrictTo_of_eq {S : Finset (Fin n)} (f : (Fin n → ℕ) → ∀ q, E q) {a : Fin n → ℕ}
    (q : ℕ) (h : msupp a = S) : restrictTo (K := K) E S f a q = f a q := by
  simp [restrictTo, h]

theorem restrictTo_of_ne {S : Finset (Fin n)} (f : (Fin n → ℕ) → ∀ q, E q) {a : Fin n → ℕ}
    (q : ℕ) (h : msupp a ≠ S) : restrictTo (K := K) E S f a q = 0 := by
  simp [restrictTo, h]

section Split

variable {V} {𝒮 : Set (Finset (Fin n))} {S : Finset (Fin n)} {h j : ℤ}
  {f : (Fin n → ℕ) → ∀ q, E q}

theorem restrictTo_mem (hf : f ∈ baseG V 𝒮 h j) :
    restrictTo (K := K) E S f ∈ baseG V {S} h j := by
  intro a q
  by_cases h1 : msupp a = S
  · rw [restrictTo_of_eq _ _ h1]
    exact ⟨(hf a q).1, fun h2 => ((hf a q).2 h2).imp_right fun h3 => h3.imp_right fun _ => h1⟩
  · rw [restrictTo_of_ne _ _ h1]
    exact ⟨zero_mem _, fun h2 => (h2 rfl).elim⟩

theorem restrictTo_baseD : restrictTo (K := K) E S (baseD n bd f) =
    baseD n bd (restrictTo (K := K) E S f) := by
  funext a q
  rw [baseD_apply]
  by_cases h1 : msupp a = S
  · rw [restrictTo_of_eq _ _ h1, restrictTo_of_eq _ _ h1, baseD_apply]
  · rw [restrictTo_of_ne _ _ h1, restrictTo_of_ne _ _ h1, map_zero]

theorem baseAct_diff_singleton (hS : Maximal (· ∈ 𝒮) S) (c : Fin n → K)
    (hf : f ∈ baseG V (𝒮 \ {S}) h j) : baseAct E (𝒮 \ {S}) c f = baseAct E 𝒮 c f := by
  funext a q
  by_cases ha : msupp a ∈ 𝒮
  · by_cases h1 : msupp a = S
    · rw [baseAct_of_notMem (𝒮 := 𝒮 \ {S}) _ _ _ (fun h2 => h2.2 h1), baseAct_of_mem _ _ _ ha]
      refine (sum_eq_zero fun i _ => ?_).symm
      have h3 : f (a + Pi.single i 1) q = 0 := eq_zero_of_mem_baseG hf q fun h2 =>
        h2.2 (hS.eq_of_ge h2.1 (h1 ▸ msupp_subset_add a i))
      rw [h3, smul_zero]
    · rw [baseAct_of_mem (𝒮 := 𝒮 \ {S}) _ _ _ ⟨ha, h1⟩, baseAct_of_mem _ _ _ ha]
  · rw [baseAct_of_notMem (𝒮 := 𝒮 \ {S}) _ _ _ (fun h2 => ha h2.1), baseAct_of_notMem _ _ _ ha]

theorem restrictTo_baseAct (hS : Maximal (· ∈ 𝒮) S) (c : Fin n → K)
    (hf : f ∈ baseG V 𝒮 h j) :
    restrictTo (K := K) E S (baseAct E 𝒮 c f) = baseAct E {S} c (restrictTo (K := K) E S f) := by
  funext a q
  by_cases h1 : msupp a = S
  · have h0 : msupp a ∈ 𝒮 := by rw [h1]; exact hS.prop
    rw [restrictTo_of_eq _ _ h1, baseAct_of_mem _ _ _ h0, baseAct_of_mem (𝒮 := {S}) _ _ _ h1]
    refine sum_congr rfl fun i _ => ?_
    by_cases h2 : msupp (a + Pi.single i 1) = S
    · rw [restrictTo_of_eq _ _ h2]
    · have h3 : f (a + Pi.single i 1) q = 0 := eq_zero_of_mem_baseG hf q fun h4 =>
        h2 (hS.eq_of_ge h4 (h1 ▸ msupp_subset_add a i))
      rw [restrictTo_of_ne _ _ h2, h3]
  · rw [baseAct_of_notMem (𝒮 := {S}) _ _ _ h1, restrictTo_of_ne _ _ h1]

theorem mem_baseG_diff (hf : f ∈ baseG V 𝒮 h j) (h0 : restrictTo (K := K) E S f = 0) :
    f ∈ baseG V (𝒮 \ {S}) h j := by
  refine fun a q => ⟨(hf a q).1, fun h1 => ?_⟩
  refine ((hf a q).2 h1).imp_right fun h2 => h2.imp_right fun h3 => ⟨h3, fun h4 => h1 ?_⟩
  rw [← restrictTo_of_eq (K := K) f q h4]
  exact congrFun (congrFun h0 a) q

theorem baseG_mono {𝒮' : Set (Finset (Fin n))} (h𝒮 : 𝒮 ⊆ 𝒮') (hf : f ∈ baseG V 𝒮 h j) :
    f ∈ baseG V 𝒮' h j :=
  fun a q => ⟨(hf a q).1,
    fun h1 => ((hf a q).2 h1).imp_right fun h2 => h2.imp_right fun h3 => h𝒮 h3⟩

theorem restrictTo_eq_self (hf : f ∈ baseG V {S} h j) : restrictTo (K := K) E S f = f := by
  funext a q
  by_cases h1 : msupp a = S
  · exact restrictTo_of_eq _ _ h1
  · rw [restrictTo_of_ne _ _ h1]
    exact (eq_zero_of_mem_baseG hf q h1).symm

end Split

/-- The exact sequence that splits off the part of the complex with a maximal support. -/
noncomputable def splitSeq {𝒮 : Set (Finset (Fin n))} (h𝒮 : 𝒮.OrdConnected)
    {S : Finset (Fin n)} (hS : Maximal (· ∈ 𝒮) S) :
    ExactSeq (base hbd V (𝒮 \ {S}) (ordConnected_diff_singleton h𝒮 hS)) (base hbd V 𝒮 h𝒮)
      (base hbd V {S} Set.ordConnected_singleton) where
  i := LinearMap.id
  p := restrictTo E S
  i_mem hf := baseG_mono Set.sdiff_subset hf
  p_mem hf := restrictTo_mem hf
  i_D _ := rfl
  p_D _ := restrictTo_baseD
  i_act c hf := baseAct_diff_singleton hS c hf
  p_act c hf := restrictTo_baseAct hS c hf
  i_inj _ h := h
  exact {_ _ f} hf h0 := ⟨f, mem_baseG_diff hf h0, rfl⟩
  surj {_ _ f} hf := ⟨f, baseG_mono (Set.singleton_subset_iff.mpr hS.prop) hf,
    restrictTo_eq_self hf⟩

end Exact

end TopComb.ShatterHelly
