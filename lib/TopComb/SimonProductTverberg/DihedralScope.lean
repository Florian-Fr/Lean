module

public import TopComb.SimonProductTverberg.Basic
public import TopComb.Index.Dihedral.Unshielded

@[expose] public section

/-!
# Scope of the swap-equivariant endpoint argument

At the equal-dimension binary endpoint, the dihedral zero theorem applies directly
to a factor-symmetric continuous map. Here we verify the symmetry hypothesis, and
show by a continuous coordinate projection that it is not automatic for arbitrary
maps. This does not assert a counterexample to Simon's coincidence conclusion.
-/

noncomputable section

open Finset TopComb.Examples

namespace TopComb.SimonProductTverberg

variable {c d : ℕ}

/-- The ambient space of a product of two simplices of the same dimension. -/
abbrev SwappedAmbient (c : ℕ) := Ambient (fun _ : Fin 2 => c+1)

/-- The factor-swap operation on the grid commutes with swapping labels. -/
theorem gridPoint_swap (x : Fin 2 → Sphere c) (b : Fin 2 → ZMod 2) :
    gridPoint (m := fun _ : Fin 2 => c) (x ∘ Equiv.swap 0 1) b =
      gridPoint x (b ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 := by
  funext i
  simp [gridPoint,Function.comp_def]

/-- Factor symmetry on the simplex product suffices to obtain the swap
equivariance of the regular test array. -/
theorem testMap_swap_of_symmetric (f : SwappedAmbient c → Fin d → ℝ)
    (hsym : ∀ z ∈ simplexProduct (fun _ : Fin 2 => c+1), f (z ∘ Equiv.swap 0 1) = f z)
    (x : Fin 2 → Sphere c) (l : Fin d) (b : Fin 2 → ZMod 2) :
    testMap (m := fun _ : Fin 2 => c) f (x ∘ Equiv.swap 0 1) l b =
      testMap f x l (b ∘ Equiv.swap 0 1) := by
  have hval (a : Fin 2 → ZMod 2) :
      f (gridPoint (m := fun _ : Fin 2 => c) (x ∘ Equiv.swap 0 1) a) =
        f (gridPoint x (a ∘ Equiv.swap 0 1)) := by
    rw [gridPoint_swap]
    exact hsym _ (gridPoint_mem _ _)
  simp only [testMap,hval]
  congr 2
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (ZMod 2))) _ _
    fun _ => rfl

/-- Symmetric-map equal-dimension binary endpoint in Theorem 1.5(b)'s power-of-two
case, for d = 2^s, s ≥ 2. The conclusion consists of actual rectangular points. The condition
s ≥ 2 comes from the zero theorem for the dihedral group that is used in the proof. -/
theorem exists_points_dihedral_symmetric (s : ℕ) (hs : 2 ≤ s)
    (f : SwappedAmbient (3*2^(s-1)) → Fin (2^s) → ℝ)
    (hf : ContinuousOn f (simplexProduct (fun _ : Fin 2 => 3*2^(s-1)+1)))
    (hsym : ∀ z ∈ simplexProduct (fun _ : Fin 2 => 3*2^(s-1)+1), f (z ∘ Equiv.swap 0 1) = f z) :
    HasPoints (A := fun _ => ZMod 2) f := by
  let c := 3*2^(s-1)
  let F := testMap (m := fun _ : Fin 2 => c) f
  let G : TopComb.Dihedral.Pt (c+0) → Fin 2 → Fin 0 → ℝ := 0
  have hFG : TopComb.Dihedral.IsD4Map F G :=
    ⟨continuous_testMap hf, continuous_const, sum_testMap f, testMap_update_neg f,
      fun _ _ _ i => Fin.elim0 i, testMap_swap_of_symmetric f hsym, fun _ _ i => Fin.elim0 i⟩
  obtain ⟨x,hx⟩ := TopComb.Dihedral.exists_zero_two_pow_unshielded
    (s := s) (m := 2^s) (c := c) (e := 0) hs rfl rfl hFG
  exact points_of_testMap_zero hx.1

/-- For every equal sphere dimension and positive target dimension there is a continuous
map for which the factor-swap equation fails. This is a counterexample only to that
equivariance equation, not to the rectangular coincidence theorem. -/
theorem exists_testMap_not_swap_equivariant (c d : ℕ) (hd : 0 < d) :
    ∃ f : SwappedAmbient c → Fin d → ℝ, Continuous f ∧
      ∃ (x : Fin 2 → Sphere c) (l : Fin d) (b : Fin 2 → ZMod 2),
        testMap (m := fun _ : Fin 2 => c) f (x ∘ Equiv.swap 0 1) l b ≠
          testMap f x l (b ∘ Equiv.swap 0 1) := by
  classical
  obtain ⟨u⟩ := sphere_nonempty c
  have hne : binaryPoint u 0 ≠ binaryPoint u 1 := by
    intro he
    have hdisj := binaryPoint_disjoint u (show (0 : ZMod 2) ≠ 1 by decide)
    rw [he] at hdisj
    have hn := supp_nonempty_of_mem_Simplex (binaryPoint_mem u 1)
    obtain ⟨v,hv⟩ := hn
    exact (Finset.disjoint_left.mp hdisj) hv hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  let f : SwappedAmbient c → Fin d → ℝ := fun z _ => z 0 j
  let x : Fin 2 → Sphere c := fun _ => u
  let b : Fin 2 → ZMod 2 := Pi.single 1 1
  refine ⟨f, continuous_pi fun _ => (continuous_apply j).comp (continuous_apply (0 : Fin 2)),
    x, ⟨0,hd⟩, b, ?_⟩
  have hswap : x ∘ Equiv.swap 0 1 = x := rfl
  rw [hswap]
  intro h
  have he : f (gridPoint (m := fun _ : Fin 2 => c) x b) ⟨0,hd⟩ =
      f (gridPoint x (b ∘ Equiv.swap 0 1)) ⟨0,hd⟩ := by
    unfold testMap at h
    exact sub_left_inj.mp h
  apply hj
  simpa [f,gridPoint,x,b,Function.comp_def] using he

end TopComb.SimonProductTverberg
