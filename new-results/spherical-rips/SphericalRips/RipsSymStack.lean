import SphericalRips.RipsSymPolygon
import SphericalRips.RipsCardinalEqStack

/-!
# The triangular stack: tight pairs and symmetry group (Lemma `lem:stack`, remainder)

The package proves that the listed pairs of `Σ` are tight, the pair bound, stationarity and
rigidity (`stack_tight_uu`, `stack_tight_uv`, `stack_pairBound`, `stack_posStressed`,
`stack_rigid`). This file completes Lemma `lem:stack`:

* the full Gram matrix of `Σ` (`inner_stack`), with the values `h = ⟪z, uᵢ⟫`,
  `γ = ⟪uᵢ, vᵢ⟫ = 2a - 3ah` and `⟪vᵢ, vⱼ⟫ = (3a² - 1)/2`;
* the tight pairs are *exactly* `{uᵢ, uⱼ}`, `{uᵢ, vⱼ}` (`i ≠ j`) and `{z, vᵢ}`, all other pairs
  having inner product strictly greater than `-a₉` (`stack_tight_iff`, `stack_lt_of_not_tight`);
* the orthogonal symmetry group of `Σ` is the dihedral group of order six fixing `z`
  (`stackSymmEquiv : DihedralGroup 3 ≃* symmGroup stack`, acting diagonally on the two layers),
  with rotations of determinant `1` and reflections of determinant `-1`
  (`isoDet_stackSymmEquiv`), so the orientation-preserving subgroup is `C₃`
  (`stackSymmPlusEquiv`);
* `lem_stack`: the whole lemma in one statement.
-/

noncomputable section

open Real Finset DihedralGroup
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## The Gram matrix -/

/-- `γ = ⟪uᵢ, vᵢ⟫`. -/
def stackGamma : ℝ := stackRu * stackRv - aP 9 * stackH

/-- `⟪vᵢ, vⱼ⟫` for `i ≠ j`. -/
def stackW2 : ℝ := (3 * aP 9 ^ 2 - 1) / 2

/-- The Gram matrix of `Σ`. -/
def stackGram : StackIdx → StackIdx → ℝ
  | .inl i, .inl j => if i = j then 1 else -aP 9
  | .inl i, .inr (.inl j) => if i = j then stackGamma else -aP 9
  | .inr (.inl i), .inl j => if i = j then stackGamma else -aP 9
  | .inr (.inl i), .inr (.inl j) => if i = j then 1 else stackW2
  | .inl _, .inr (.inr _) => stackH
  | .inr (.inr _), .inl _ => stackH
  | .inr (.inl _), .inr (.inr _) => -aP 9
  | .inr (.inr _), .inr (.inl _) => -aP 9
  | .inr (.inr _), .inr (.inr _) => 1

theorem inner_stack (I J : StackIdx) : ⟪stack I, stack J⟫ = stackGram I J := by
  have hR := stackRu_mul_Rv; have hu := stackRu_sq; have hv := stackRv_sq
  have hs := stackH_sq
  rcases I with i | i | u <;> rcases J with j | j | w <;>
    simp only [stack, stackGram, inner_stackPt, inner_stackPt_zN, inner_zN_stackPt,
      inner_zN_zN]
  · split_ifs
    · linear_combination hu
    · linear_combination (-1 / 2 : ℝ) * hu + (1 / 2 : ℝ) * hs
  · split_ifs
    · simp only [stackGamma]; ring
    · linear_combination (-1 / 2 : ℝ) * hR
  · split_ifs
    · simp only [stackGamma]; ring
    · linear_combination (-1 / 2 : ℝ) * hR
  · split_ifs
    · linear_combination hv
    · simp only [stackW2]; linear_combination (-1 / 2 : ℝ) * hv

/-- Numerical facts: `0 < h < 1/8` and `γ > h`. -/
theorem stackH_lt_eighth : stackH < 1 / 8 := by
  have hs := stackH_sq; have h1 := a9_bounds.1; have h0 := stackH_pos
  nlinarith

theorem stackGamma_eq : stackGamma = 2 * aP 9 - 3 * aP 9 * stackH := by
  rw [stackGamma, stackRu_mul_Rv]; ring

theorem stackGamma_gt_h : stackH < stackGamma := by
  rw [stackGamma_eq]
  have h1 := a9_bounds.1; have h2 := a9_bounds.2; have := stackH_lt_eighth
  have h0 := stackH_pos
  nlinarith

theorem stackGamma_lt_one : stackGamma < 1 := by
  rw [stackGamma_eq]
  have h2 := a9_bounds.2; have h1 := a9_bounds.1; have h0 := stackH_pos
  nlinarith

theorem neg_a_lt_stackH : -aP 9 < stackH := by linarith [stackH_pos, a9_bounds.1]

theorem neg_a_lt_stackW2 : -aP 9 < stackW2 := by
  have h1 := a9_bounds.1; unfold stackW2; nlinarith

theorem stackH_lt_one : stackH < 1 := by linarith [stackH_lt_eighth]

/-! ## The tight pairs (first assertion of `lem:stack`) -/

/-- The listed tight pairs of `Σ`: `{uᵢ,uⱼ}` and `{uᵢ,vⱼ}` with `i ≠ j`, and `{z,vᵢ}`. -/
def StackTight : StackIdx → StackIdx → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr (.inl j) => i ≠ j
  | .inr (.inl i), .inl j => i ≠ j
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

/-- **`lem:stack`, tight pairs.** The tight pairs of `Σ` at `r_9` are exactly the listed ones. -/
theorem stack_tight_iff (I J : StackIdx) : ⟪stack I, stack J⟫ = -aP 9 ↔ StackTight I J := by
  rw [inner_stack]
  have hγ := stackGamma_gt_h; have hh := neg_a_lt_stackH; have hw := neg_a_lt_stackW2
  have ha := a9_bounds.1
  rcases I with i | i | u <;> rcases J with j | j | w <;> simp only [stackGram, StackTight] <;>
    (try split_ifs) <;> simp_all <;> linarith

/-- **`lem:stack`, strictness.** Every pair of distinct points of `Σ` that is not listed has
inner product strictly greater than `-a₉`. -/
theorem stack_lt_of_not_tight {I J : StackIdx} (hIJ : I ≠ J) (h : ¬ StackTight I J) :
    -aP 9 < ⟪stack I, stack J⟫ := by
  rcases (stack_pairBound I J hIJ).lt_or_eq with h' | h'
  · exact h'
  · exact absurd ((stack_tight_iff I J).mp h'.symm) h

/-! ## The symmetry group `D₃` -/

/-- The diagonal action of a permutation of `Fin 3` on both layers, fixing `z`. -/
def stackDiag : Equiv.Perm (Fin 3) →* Equiv.Perm StackIdx where
  toFun σ := Equiv.sumCongr σ (Equiv.sumCongr σ (Equiv.refl Unit))
  map_one' := by ext I; rcases I with i | i | u <;> rfl
  map_mul' σ τ := by ext I; rcases I with i | i | u <;> rfl

@[simp] theorem stackDiag_inl (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    stackDiag σ (.inl i) = .inl (σ i) := rfl

@[simp] theorem stackDiag_inr_inl (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    stackDiag σ (.inr (.inl i)) = .inr (.inl (σ i)) := rfl

@[simp] theorem stackDiag_inr_inr (σ : Equiv.Perm (Fin 3)) (u : Unit) :
    stackDiag σ (.inr (.inr u)) = .inr (.inr u) := rfl

theorem stackDiag_injective : Function.Injective stackDiag := by
  intro σ τ h; refine Equiv.ext fun i => ?_
  have := congrArg (fun f : Equiv.Perm StackIdx => f (.inl i)) h
  simpa using this

/-- The dihedral action of `D₃` on `Fin 3 = ZMod 3`. -/
def dihedralPermFin3 : DihedralGroup 3 →* Equiv.Perm (Fin 3) := dihedralPerm 3

theorem dihedralPermFin3_injective : Function.Injective dihedralPermFin3 :=
  dihedralPerm_injective (p := 3) le_rfl

/-- Every permutation of the three directions is dihedral. -/
theorem dihedralPermFin3_surjective : Function.Surjective dihedralPermFin3 := by
  have hcard : Fintype.card (DihedralGroup 3) = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [DihedralGroup.card, Fintype.card_perm]; rfl
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨dihedralPermFin3_injective, hcard⟩).2

/-- The action of `D₃` on the stack labels. -/
def stackPerm : DihedralGroup 3 →* Equiv.Perm StackIdx := stackDiag.comp dihedralPermFin3

theorem stackPerm_injective : Function.Injective stackPerm :=
  stackDiag_injective.comp dihedralPermFin3_injective

theorem stackGram_diag (σ : Equiv.Perm (Fin 3)) (I J : StackIdx) :
    stackGram (stackDiag σ I) (stackDiag σ J) = stackGram I J := by
  rcases I with i | i | u <;> rcases J with j | j | w <;>
    simp [stackGram, σ.injective.eq_iff]

theorem range_stackPerm : stackPerm.range = gramPerms stack := by
  ext σ
  constructor
  · rintro ⟨g, rfl⟩ I J
    rw [stackPerm, MonoidHom.comp_apply, inner_stack, inner_stack]
    exact stackGram_diag _ I J
  · intro hσ
    have hG : ∀ I J, stackGram (σ I) (σ J) = stackGram I J := by
      intro I J; rw [← inner_stack, ← inner_stack]; exact hσ I J
    have hγ := stackGamma_gt_h; have hh := neg_a_lt_stackH; have hw := neg_a_lt_stackW2
    have ha := a9_bounds.1; have hγ1 := stackGamma_lt_one; have hh1 := stackH_lt_one
    set z : StackIdx := .inr (.inr ())
    -- `z` is the only label with no partner at inner product `γ`
    have hz : σ z = z := by
      by_contra hne
      have hpart : ∃ J, stackGram (σ z) J = stackGamma := by
        rcases hσz : σ z with i | i | u
        · exact ⟨.inr (.inl i), by simp [stackGram]⟩
        · exact ⟨.inl i, by simp [stackGram]⟩
        · exact absurd hσz hne
      obtain ⟨J, hJ⟩ := hpart
      obtain ⟨J', rfl⟩ := σ.surjective J
      rw [hG] at hJ
      rcases J' with j | j | u <;> simp only [z, stackGram] at hJ <;> linarith
    -- the upper layer is preserved (inner product `h` with `z`)
    have hup : ∀ i, ∃ j, σ (.inl i) = .inl j := by
      intro i
      have h := hG (.inl i) z
      rw [hz] at h
      rcases hσi : σ (.inl i) with j | j | u
      · exact ⟨j, rfl⟩
      · rw [hσi] at h; simp only [z, stackGram] at h; linarith
      · rw [hσi] at h; simp only [z, stackGram] at h; linarith
    have hlow : ∀ i, ∃ j, σ (.inr (.inl i)) = .inr (.inl j) := by
      intro i
      have h := hG (.inr (.inl i)) z
      rw [hz] at h
      rcases hσi : σ (.inr (.inl i)) with j | j | u
      · rw [hσi] at h; simp only [z, stackGram] at h; linarith
      · exact ⟨j, rfl⟩
      · rw [hσi] at h; simp only [z, stackGram] at h; linarith
    choose f hf using hup
    choose f' hf' using hlow
    -- the two layers are permuted in the same way (the pairs `uᵢ vᵢ` at inner product `γ`)
    have hff' : ∀ i, f' i = f i := by
      intro i
      have h := hG (.inl i) (.inr (.inl i))
      rw [hf, hf'] at h
      by_contra hne
      have hne' : ¬ (f i = f' i) := fun e => hne e.symm
      simp [stackGram, hne'] at h; linarith
    have hfinj : Function.Injective f := by
      intro i j h
      have := (hf i).trans (h ▸ (hf j).symm)
      exact Sum.inl_injective (σ.injective this)
    let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective f hfinj.bijective_of_finite
    obtain ⟨g, hg⟩ := dihedralPermFin3_surjective τ
    refine ⟨g, Equiv.ext fun I => ?_⟩
    rw [stackPerm, MonoidHom.comp_apply, hg]
    rcases I with i | i | u
    · rw [hf]; rfl
    · rw [hf', hff']; rfl
    · rw [show (Sum.inr (Sum.inr u) : StackIdx) = z from rfl, hz]; rfl

/-- The points `u₀, u₁, u₂` span `ℝ³`. -/
theorem span_stack_upper :
    Submodule.span ℝ (Set.range fun i : Fin 3 => stack (.inl i)) = ⊤ := by
  have ha := a9_bounds.2
  refine span_eq_top_of_inner_const (c := -aP 9) ?_ ?_ (by linarith [a9_bounds.1]) ?_ (by simp)
  · intro i; rw [inner_stack]; simp [stackGram]
  · intro i j hij; rw [inner_stack]; simp [stackGram, hij]
  · simp only [Fintype.card_fin]; norm_num; linarith

theorem span_stack : Submodule.span ℝ (Set.range stack) = ⊤ := by
  rw [eq_top_iff, ← span_stack_upper]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩

/-- **`lem:stack`, symmetry group.** The orthogonal symmetry group of `Σ` is the dihedral group
of order six, acting diagonally on the two layers and fixing `z`. -/
def stackSymmEquiv : DihedralGroup 3 ≃* symmGroup stack :=
  symmEquivOf stack_injective span_stack stackPerm stackPerm_injective range_stackPerm

theorem stackSymmEquiv_apply (g : DihedralGroup 3) (I : StackIdx) :
    (stackSymmEquiv g : OrthEu 3) (stack I) = stack (stackPerm g I) :=
  symmEquivOf_apply _ _ _ _ _ g I

/-- Every symmetry of `Σ` fixes `z`. -/
theorem symmGroup_stack_fix_z (g : symmGroup stack) :
    (g : OrthEu 3) (stack (.inr (.inr ()))) = stack (.inr (.inr ())) := by
  obtain ⟨d, rfl⟩ := stackSymmEquiv.surjective g
  rw [stackSymmEquiv_apply]; rfl

/-- Rotations of `Σ` have determinant `1`, reflections determinant `-1`. -/
theorem isoDet_stackSymmEquiv (g : DihedralGroup 3) :
    isoDet 3 (stackSymmEquiv g) = ((dihedralSign 3 g : ℤ) : ℝ) := by
  refine dihedral_hom_eq_sign (by decide) ((isoDet 3).comp ((symmGroup stack).subtype.comp
    stackSymmEquiv.toMonoidHom)) ?_ g
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom]
  have hap := stackSymmEquiv_apply (sr 0)
  have e1 : stackPerm (sr 0) (.inl 1) = .inl 2 := rfl
  have e2 : stackPerm (sr 0) (.inl 2) = .inl 1 := rfl
  have e0 : stackPerm (sr 0) (.inl 0) = .inl 0 := rfl
  have ez : stackPerm (sr 0) (.inr (.inr ())) = .inr (.inr ()) := rfl
  apply isoDet_eq_neg_one_of_swap (u := stack (.inl 1)) (v := stack (.inl 2))
    (T := {stack (.inl 0), stack (.inr (.inr ()))})
  · intro h; exact absurd (stack_injective h) (by decide)
  · rw [stack_unit, stack_unit]
  · rw [hap, e1]
  · rw [hap, e2]
  · rintro w (rfl | rfl)
    · refine ⟨by rw [hap, e0], ?_⟩
      rw [inner_sub_left, inner_stack, inner_stack]; simp [stackGram]
    · refine ⟨by rw [hap, ez], ?_⟩
      rw [inner_sub_left, inner_stack, inner_stack]; simp [stackGram]
  · rw [eq_top_iff, ← span_stack_upper]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- `Σ` is preserved by a reflection of determinant `-1`. -/
theorem exists_stackSymm_det_neg : ∃ g ∈ symmGroup stack, isoDet 3 g = -1 :=
  ⟨stackSymmEquiv (sr 0), (stackSymmEquiv (sr 0)).2, by rw [isoDet_stackSymmEquiv]; simp⟩

/-- **`lem:stack`, orientation-preserving subgroup `C₃`.** -/
def stackSymmPlusEquiv : Multiplicative (ZMod 3) ≃* symmGroupPlus stack :=
  plusEquivOfDihedral _ isoDet_stackSymmEquiv

theorem stackSymmPlusEquiv_apply (a : Multiplicative (ZMod 3)) :
    (stackSymmPlusEquiv a : OrthEu 3) = stackSymmEquiv (r a.toAdd) := rfl

/-- **Lemma `lem:stack`** (all assertions): the tight pairs of `Σ` at `r_9` are exactly the
listed ones, all other distinct pairs having inner product greater than `-a₉`; `Σ` is stationary
(positively stressed) and rigid at the closed bound `r_9`; its orthogonal symmetry group is the
dihedral group of order six fixing `z`, with reflections of determinant `-1` and
orientation-preserving subgroup `C₃`. -/
theorem lem_stack :
    (∀ I J, ⟪stack I, stack J⟫ = -aP 9 ↔ StackTight I J) ∧
    (∀ I J, I ≠ J → ¬ StackTight I J → -aP 9 < ⟪stack I, stack J⟫) ∧
    PosStressed stack (aP 9) ∧ Rigid stack (aP 9) ∧
    Nonempty (DihedralGroup 3 ≃* symmGroup stack) ∧
    (∀ g ∈ symmGroup stack, g (stack (.inr (.inr ()))) = stack (.inr (.inr ()))) ∧
    (∃ g ∈ symmGroup stack, isoDet 3 g = -1) ∧
    Nonempty (Multiplicative (ZMod 3) ≃* symmGroupPlus stack) :=
  ⟨stack_tight_iff, fun _ _ h h' => stack_lt_of_not_tight h h', stack_posStressed, stack_rigid,
    ⟨stackSymmEquiv⟩, fun g hg => symmGroup_stack_fix_z ⟨g, hg⟩, exists_stackSymm_det_neg,
    ⟨stackSymmPlusEquiv⟩⟩

end SphericalRips
