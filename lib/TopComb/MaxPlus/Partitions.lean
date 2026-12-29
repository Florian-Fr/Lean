module

public import TopComb.MaxPlus.Maxima

/-! # Max-plus Tverberg partitions, Theorems 9, 11 and 12 of arXiv:0804.1361 -/

@[expose] public section
noncomputable section
namespace TopComb.MaxPlus
open TropicalConvexity Equiv Finset
open scoped Classical

variable {D J : Type} {r q : ℕ}

/-- An unordered partition records the set of color classes. -/
def parts (c : J → Fin q) : Set (Set J) := Set.range fun k => c ⁻¹' {k}

private theorem recover {a b : J → Fin q} (h : parts a = parts b) (f : Fin q → J)
    (ha : ∀ k, a (f k) = k) (hb : ∀ k, b (f k) = k) : a = b := by
  funext j
  have hm : a ⁻¹' {a j} ∈ parts b := h ▸ (Set.mem_range_self (a j))
  obtain ⟨k,hk⟩ := hm
  change b ⁻¹' {k} = a ⁻¹' {a j} at hk
  have hi : b j = k := show j ∈ b ⁻¹' {k} by rw [hk]; rfl
  have hj : a (f k) = a j := show f k ∈ a ⁻¹' {a j} by rw [← hk]; exact hb k
  rw [hi, ← hj, ha]

variable [Fintype J] [Fintype D]

/-- **Theorem 12** of arXiv:0804.1361. For `q = r+1 ≥ 2` there are at least
`(r!)^d` unordered partitions of the point indices, including configurations
with minus infinity entries. -/
theorem sierksma [NeZero r] (x : J → D → WithBot ℝ)
    (hj : Fintype.card J = (Fintype.card D + 1) * r + 1) :
    ∃ P : Finset (Set (Set J)), #P = r.factorial ^ Fintype.card D ∧
      ∀ A ∈ P, ∃ c : J → Fin (r+1), Function.Surjective c ∧ Meets x c ∧ parts c = A := by
  obtain ⟨e,he⟩ := ordered x hj
  choose g hg using he
  let c (σ) := label σ (g σ) ∘ e.symm
  have hc (σ k) : c σ (e (anchor D k)) = k := by simp [c]
  have hi : Function.Injective (parts ∘ c) := by
    intro σ τ h
    have hce := recover (a := c σ) (b := c τ) h (e ∘ anchor D) (hc σ) (hc τ)
    apply label_inj (g := g σ) (h := g τ)
    funext u
    simpa [c] using congrFun hce (e u)
  refine ⟨univ.image (parts ∘ c), ?_, ?_⟩
  · rw [card_image_of_injective _ hi]
    simp [Fintype.card_perm]
  · intro A hA
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hA
    exact ⟨c σ, fun k => ⟨_,hc σ k⟩, hg σ, rfl⟩

/-- **Theorem 11** of arXiv:0804.1361, including a single part. -/
theorem tverberg (x : J → D → WithBot ℝ) (hq : 1 ≤ q)
    (hj : Fintype.card J = (Fintype.card D + 1) * (q - 1) + 1) :
    ∃ c : J → Fin q, Function.Surjective c ∧ Meets x c := by
  cases q with
  | zero => omega
  | succ r =>
    by_cases hr : r = 0
    · subst r
      have : Nonempty J := Fintype.card_pos_iff.mp (by simp [hj])
      obtain ⟨j⟩ := this
      refine ⟨fun _ => 0, fun k => ⟨j,by omega⟩, x j, fun k => ?_⟩
      refine ⟨{x j}, fun _ => 0, ?_, by simp, by simp⟩
      intro u hu
      have hh : u = x j := mem_singleton.mp hu
      exact ⟨j, show (0 : Fin (0+1)) = k by omega, hh.symm⟩
    let : NeZero r := ⟨hr⟩
    obtain ⟨P,hP,hm⟩ := sierksma (r := r) x hj
    obtain ⟨A,hA⟩ := card_pos.mp (show 0 < #P by rw [hP]; exact pow_pos r.factorial_pos _)
    obtain ⟨c,hc,he,_⟩ := hm A hA
    exact ⟨c,hc,he⟩

/-- **Theorem 9** of arXiv:0804.1361. Radon partition in the presence of
minus infinity coordinates. -/
theorem radon (x : J → D → WithBot ℝ) (hj : Fintype.card J = Fintype.card D + 2) :
    ∃ c : J → Fin 2, Function.Surjective c ∧ Meets x c :=
  tverberg x (by decide) (by omega)

end TopComb.MaxPlus
