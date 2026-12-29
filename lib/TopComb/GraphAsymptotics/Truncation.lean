module

public import TopComb.GraphAsymptotics.ConeTor

/-!
# Truncation of chain complexes of letter modules

Let `C` be a chain complex of letter modules, in degrees `≥ 0`, with homology of finite dimension at
every multiset of labels, and let `T` be the iterated cone for a list of vertices. The homology of
`T(C)` in degree `i` is compared here with `Tor_0(H_i(C))`. The difference of the dimensions is
bounded by the dimensions of `Tor_p(H_q(C))` with `q < i` and `p ∈ {i - q, i - q + 1}`. So the
difference is small if the homology of `C` in the degrees below `i` is small.

The proof is an induction on `i`. The kernel `K` of the chain map `C ⟶ H_0(C)` is a quotient of an
acyclic complex `P`. The kernel `C'` of `P ⟶ K` has the homology of `C`, shifted by one degree, and
the homology of `T(C')` in degree `i` agrees with that of `T(C)` in degree `i + 1` up to the terms
`Tor_{i+1}(H_0(C))` and `Tor_{i+2}(H_0(C))`. This replaces the vertex explosion spectral
sequence, Proposition 3.9 of arXiv:2510.00201.

## Main results

* `TopComb.GraphAsymptotics.exists_homologyShift`: the complex `C'`.
* `TopComb.GraphAsymptotics.abs_letterDim_homology_iteratedCone_sub_le`: **the truncation lemma**.
* `TopComb.GraphAsymptotics.isLittleO_homology_iteratedCone_sub`: the version for the growth of
  dimensions.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module HomologicalComplex Asymptotics Finset

universe u

namespace TopComb.GraphAsymptotics

/-! ### The kernel of the map to the homology in degree zero -/

section Kernel

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]

/-- An epimorphism of chain complexes is an epimorphism on homology in degree zero. -/
theorem epi_homologyMap_zero {C D : ChainComplex 𝒜 ℕ} (f : C ⟶ D) [Epi f] :
    Epi (homologyMap f 0) := by
  have h1 : Epi (C.pOpcycles 0 ≫ opcyclesMap f 0) := by
    rw [p_opcyclesMap]
    infer_instance
  have h2 : Epi (opcyclesMap f 0) := epi_of_epi (C.pOpcycles 0) _
  have h3 : Epi (C.isoHomologyι₀.inv ≫ homologyMap f 0) := by
    rw [ChainComplex.isoHomologyι₀_inv_naturality]
    infer_instance
  exact epi_of_epi C.isoHomologyι₀.inv _

/-- The short exact sequence of an epimorphism and its kernel. -/
theorem shortExact_kernel {A B : 𝒜} (f : A ⟶ B) [Epi f] :
    (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact where
  exact := ShortComplex.exact_kernel f

variable (C : ChainComplex 𝒜 ℕ)

/-- The kernel of `C ⟶ H_0(C)` has no homology in degree zero. -/
theorem isZero_homology_kernel_toHomologyZero :
    IsZero ((kernel (toHomologyZero C)).homology 0) := by
  have h := shortExact_kernel (toHomologyZero C)
  have h1 : homologyMap (kernel.ι (toHomologyZero C)) 0 = 0 := by
    rw [← cancel_mono (homologyMap (toHomologyZero C) 0), ← homologyMap_comp, kernel.condition]
    simp
  exact (h.homology_exact₁ 1 0 rfl).isZero_of_both_zeros
    ((isZero_single_obj_homology _ _ _ _ one_ne_zero).eq_zero_of_src _) h1

/-- The kernel of `C ⟶ H_0(C)` has the homology of `C` in the positive degrees. -/
theorem nonempty_homology_kernel_toHomologyZero_iso (q : ℕ) :
    Nonempty ((kernel (toHomologyZero C)).homology (q + 1) ≅ C.homology (q + 1)) := by
  have h := shortExact_kernel (toHomologyZero C)
  have h1 : Mono (homologyMap (kernel.ι (toHomologyZero C)) (q + 1)) :=
    (h.homology_exact₁ (q + 2) (q + 1) rfl).mono_g
      ((isZero_single_obj_homology _ _ _ _ (by omega)).eq_zero_of_src _)
  have h2 : Epi (homologyMap (kernel.ι (toHomologyZero C)) (q + 1)) :=
    (h.homology_exact₂ (q + 1)).epi_f
      ((isZero_single_obj_homology _ _ _ _ (by omega)).eq_zero_of_tgt _)
  have := isIso_of_mono_of_epi (homologyMap (kernel.ι (toHomologyZero C)) (q + 1))
  exact ⟨asIso (homologyMap (kernel.ι (toHomologyZero C)) (q + 1))⟩

end Kernel

/-! ### The truncation lemma -/

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

variable (l : List (ConeDatum X)) (C : ChainComplex (LetterModule X I F) ℕ)

/-- In degree zero, the homology of the iterated cone of `C` is `Tor_0(H_0(C))`. -/
theorem isIso_homologyMap_iteratedCone_toHomologyZero :
    IsIso (homologyMap ((iteratedCone l).map (toHomologyZero C)) 0) := by
  have h := shortExact_iteratedCone l (shortExact_kernel (toHomologyZero C))
  have h1 : Mono (homologyMap ((iteratedCone l).map (toHomologyZero C)) 0) :=
    (h.homology_exact₂ 0).mono_g ((isZero_homology_iteratedCone (n := 1) l (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact isZero_homology_kernel_toHomologyZero C) 0 one_pos).eq_zero_of_src _)
  have h2 : Epi ((iteratedCone l).map (toHomologyZero C)) := h.epi_g
  have h3 := epi_homologyMap_zero ((iteratedCone l).map (toHomologyZero C))
  exact isIso_of_mono_of_epi _

/-- The homology of the iterated cone of `C` in degree zero is `Tor_0(H_0(C))`. -/
def homologyIteratedConeZeroIso :
    ((iteratedCone l).obj C).homology 0 ≅ (coneTor l 0).obj (C.homology 0) :=
  @asIso _ _ _ _ (homologyMap ((iteratedCone l).map (toHomologyZero C)) 0)
    (isIso_homologyMap_iteratedCone_toHomologyZero l C)

variable [∀ i c, FiniteDimensional F ((C.homology i).obj c)]

/-- **The shift of the homology by one degree.** There is a chain complex `C'` with the homology
`H_q(C') = H_{q+1}(C)`, such that the homology of its iterated cones agrees with that for `C`,
shifted by one degree, up to terms `Tor_p(H_0(C))`. -/
theorem exists_homologyShift : ∃ C' : ChainComplex (LetterModule X I F) ℕ,
    (∀ q, Nonempty (C'.homology q ≅ C.homology (q + 1))) ∧
    ∀ (l : List (ConeDatum X)) (i : ℕ) (c : LetterContent X I),
      letterDim (((iteratedCone l).obj C).homology (i + 1)) c ≤
        letterDim (((iteratedCone l).obj C').homology i) c +
          letterDim ((coneTor l (i + 1)).obj (C.homology 0)) c ∧
      letterDim (((iteratedCone l).obj C').homology i) c ≤
        letterDim ((coneTor l (i + 2)).obj (C.homology 0)) c +
          letterDim (((iteratedCone l).obj C).homology (i + 1)) c := by
  have hK := shortExact_kernel (toHomologyZero C)
  obtain ⟨P, p, hP, hp⟩ := exists_acyclic_epi _ (isZero_homology_kernel_toHomologyZero C)
  have hC' := shortExact_kernel p
  have hfin : ∀ i c, FiniteDimensional F (((kernel (toHomologyZero C)).homology i).obj c) := by
    rintro (_ | i) c
    · exact finiteDimensional_of_isZero (isZero_homology_kernel_toHomologyZero C) c
    · obtain ⟨e⟩ := nonempty_homology_kernel_toHomologyZero_iso C i
      exact finiteDimensional_of_iso e.symm c
  refine ⟨kernel p, fun q => ?_, fun l i c => ?_⟩
  · obtain ⟨e⟩ := nonempty_homology_kernel_toHomologyZero_iso C q
    exact ⟨(hC'.δIso (q + 1) q rfl ((exactAt_iff_isZero_homology _ _).1 (hP _))
      ((exactAt_iff_isZero_homology _ _).1 (hP _))).symm ≪≫ e⟩
  · have hT := shortExact_iteratedCone l hK
    have hP' := acyclic_iteratedCone l hP
    have h1 := letterDim_congr ((shortExact_iteratedCone l hC').δIso (i + 1) i rfl
      ((exactAt_iff_isZero_homology _ _).1 (hP' _))
      ((exactAt_iff_isZero_homology _ _).1 (hP' _))) c
    change letterDim (((iteratedCone l).obj (kernel (toHomologyZero C))).homology (i + 1)) c =
      letterDim (((iteratedCone l).obj (kernel p)).homology i) c at h1
    rw [← h1]
    exact ⟨@letterDim_le_of_exact _ _ _ _ _ _ (hT.homology_exact₂ (i + 1)) c
        (finite_homology_iteratedCone l _ c) (finite_coneTor l c),
      @letterDim_le_of_exact _ _ _ _ _ _ (hT.homology_exact₁ (i + 2) (i + 1) rfl) c
        (finite_coneTor l c) (finite_homology_iteratedCone l _ c)⟩

/-- The bound in the truncation lemma: the sum of the dimensions of `Tor_p(H_q(C))` over all `q < i`
and `p ∈ {i - q, i - q + 1}`. -/
def truncationBound (l : List (ConeDatum X)) (C : ChainComplex (LetterModule X I F) ℕ) (i : ℕ)
    (c : LetterContent X I) : ℕ :=
  ∑ q ∈ range i, (letterDim ((coneTor l (i - q)).obj (C.homology q)) c +
    letterDim ((coneTor l (i - q + 1)).obj (C.homology q)) c)

/-- **The truncation lemma**, as two inequalities. -/
theorem letterDim_homology_iteratedCone_le (i : ℕ) (c : LetterContent X I) :
    letterDim (((iteratedCone l).obj C).homology i) c ≤
        letterDim ((coneTor l 0).obj (C.homology i)) c + truncationBound l C i c ∧
      letterDim ((coneTor l 0).obj (C.homology i)) c ≤
        letterDim (((iteratedCone l).obj C).homology i) c + truncationBound l C i c := by
  induction i generalizing C with
  | zero =>
    rw [letterDim_congr (homologyIteratedConeZeroIso l C)]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | succ i ih =>
    obtain ⟨C', e, hC'⟩ := exists_homologyShift C
    have hfin : ∀ i c, FiniteDimensional F ((C'.homology i).obj c) := fun i c =>
      finiteDimensional_of_iso (e i).some.symm c
    have h1 (p q : ℕ) : letterDim ((coneTor l p).obj (C'.homology q)) c =
      letterDim ((coneTor l p).obj (C.homology (q + 1))) c :=
        letterDim_congr ((coneTor l p).mapIso (e q).some) c
    have h2 : truncationBound l C (i + 1) c = truncationBound l C' i c +
        (letterDim ((coneTor l (i + 1)).obj (C.homology 0)) c +
          letterDim ((coneTor l (i + 2)).obj (C.homology 0)) c) := by
      rw [truncationBound, sum_range_succ', truncationBound]
      simp only [h1, Nat.add_sub_add_right, Nat.sub_zero]
    obtain ⟨h3, h4⟩ := ih C'
    obtain ⟨h5, h6⟩ := hC' l i c
    rw [h1] at h3 h4
    omega

/-- **The truncation lemma.** The dimension of the homology of the iterated cone of `C` in degree
`i` differs from the dimension of `Tor_0(H_i(C))` by at most the sum of the dimensions of
`Tor_{i-q}(H_q(C))` and `Tor_{i-q+1}(H_q(C))` over all `q < i`. -/
theorem abs_letterDim_homology_iteratedCone_sub_le (i : ℕ) (c : LetterContent X I) :
    |(letterDim (((iteratedCone l).obj C).homology i) c : ℤ) -
        letterDim ((coneTor l 0).obj (C.homology i)) c| ≤
      ∑ q ∈ range i, (letterDim ((coneTor l (i - q)).obj (C.homology q)) c +
        letterDim ((coneTor l (i - q + 1)).obj (C.homology q)) c : ℤ) := by
  have h := letterDim_homology_iteratedCone_le l C i c
  have h1 : (truncationBound l C i c : ℤ) = ∑ q ∈ range i,
      (letterDim ((coneTor l (i - q)).obj (C.homology q)) c +
        letterDim ((coneTor l (i - q + 1)).obj (C.homology q)) c : ℤ) := by
    simp [truncationBound]
  rw [← h1, abs_le]
  omega

/-! ### The growth of the dimensions -/

variable {l C} {G : GrowthScale I}

omit [∀ i c, FiniteDimensional F ((C.homology i).obj c)] in
theorem isSmall_truncationBound {d i : ℕ}
    (h : ∀ q < i, ∀ p, HasSmallDim G d ((coneTor l p).obj (C.homology q))) :
    G.IsSmall d fun c => truncationBound l C i ⟨c⟩ :=
  GrowthScale.IsSmall.sum _ fun q hq => (h q (mem_range.1 hq) _).add (h q (mem_range.1 hq) _)

/-- **The truncation lemma for the growth of dimensions.** If the dimensions of `Tor_p(H_q(C))` are
small for a growth scale, for all `q < i` and all `p`, then the dimension of the homology of the
iterated cone in degree `i` agrees with that of `Tor_0(H_i(C))` up to `o(scale d)`. -/
theorem isLittleO_homology_iteratedCone_sub {d i : ℕ}
    (h : ∀ q < i, ∀ p, HasSmallDim G d ((coneTor l p).obj (C.homology q))) :
    (fun c : Multiset I => (letterDim (((iteratedCone l).obj C).homology i) ⟨c⟩ : ℝ) -
      letterDim ((coneTor l 0).obj (C.homology i)) ⟨c⟩) =o[G.filter] G.scale d :=
  (isSmall_truncationBound h).isLittleO_sub
    (fun _ => (letterDim_homology_iteratedCone_le l C i _).1)
    (fun _ => (letterDim_homology_iteratedCone_le l C i _).2)

/-- **The truncation lemma for the growth of dimensions**, with the condition that the homology of
`C` itself is small in the degrees below `i`. -/
theorem isLittleO_homology_iteratedCone_sub_of_homology {d i : ℕ}
    (h : ∀ q < i, HasSmallDim G d (C.homology q)) :
    (fun c : Multiset I => (letterDim (((iteratedCone l).obj C).homology i) ⟨c⟩ : ℝ) -
      letterDim ((coneTor l 0).obj (C.homology i)) ⟨c⟩) =o[G.filter] G.scale d :=
  isLittleO_homology_iteratedCone_sub fun q hq p => (h q hq).coneTor l p

end TopComb.GraphAsymptotics
