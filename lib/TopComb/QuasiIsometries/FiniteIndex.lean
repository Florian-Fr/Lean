module

public import TopComb.QuasiIsometries.SvarcMilnor

/-!
# Homomorphisms with finite kernel and image of finite index

Let `φ : G →* H` be a homomorphism with finite kernel whose image has finite index in the finitely
generated group `H`. Then `G` is finitely generated, and `φ` is a quasi-isometry for all word
metrics given by finite generating sets. In particular a subgroup of finite index is quasi-isometric
to the group, by the inclusion, and isomorphic groups are quasi-isometric. The proof applies the
lemma of Švarc and Milnor to the action of `G` on `H` by `g • h = φ g * h`.

## Main results

* `group_fg_of_finite_ker_of_finiteIndex_range`, `exists_isQuasiIsometry_monoidHom`
* `exists_isQuasiIsometry_subgroup`, `isQuasiIsometric_subgroup`
* `isQuasiIsometric_mulEquiv`
-/

@[expose] public section

open Set Metric Group

namespace TopComb.QuasiIsometries

variable {G H : Type*} [Group G] [Group H]

/-- The action of `G` on `H`, with a word metric, by left multiplication with the values of a
homomorphism. -/
@[instance_reducible]
def homMulAction (φ : G →* H) (T : Set H) : MulAction G (WithWordDist T) where
  smul g x := .ofGroup (φ g * x.toGroup)
  one_smul x := by
    change WithWordDist.ofGroup (φ 1 * x.toGroup) = x
    simp
  mul_smul a b x := by
    change WithWordDist.ofGroup (φ (a * b) * x.toGroup) = .ofGroup (φ a * (φ b * x.toGroup))
    simp [mul_assoc]

variable (φ : G →* H) {T : Set H} [Fact (Subgroup.closure T = ⊤)]

private theorem isIsometricSMul_hom :
    letI := homMulAction φ T
    IsIsometricSMul G (WithWordDist T) := by
  let := homMulAction φ T
  refine ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩
  change wordDist T (φ g * x.toGroup) (φ g * y.toGroup) = wordDist T x.toGroup y.toGroup
  simp

private theorem exists_net_hom [hφ : φ.range.FiniteIndex] :
    ∃ D : ℝ, ∀ y : WithWordDist T, ∃ g : G,
      dist (WithWordDist.ofGroup (A := T) (φ g * 1)) y ≤ D := by
  have : Finite (H ⧸ φ.range) := φ.range.finite_quotient_of_finiteIndex
  obtain ⟨D, hD⟩ := (finite_range fun q : H ⧸ φ.range ↦ (wordLength T q.out : ℝ)).bddAbove
  refine ⟨D, fun y ↦ ?_⟩
  have h1 : ((y.toGroup⁻¹ : H) : H ⧸ φ.range).out⁻¹ * y.toGroup⁻¹ ∈ φ.range :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  obtain ⟨g, hg⟩ := h1
  refine ⟨g⁻¹, ?_⟩
  have h2 : (φ g⁻¹ * 1)⁻¹ * y.toGroup = ((y.toGroup⁻¹ : H) : H ⧸ φ.range).out⁻¹ := by
    simp [hg]
  rw [dist_withWordDist, wordDist_def]
  simp only [h2, wordLength_inv]
  exact hD (mem_range_self _)

private theorem finite_displacementSet_hom [Finite φ.ker] (hT : T.Finite) (r : ℝ) :
    letI := homMulAction φ T
    (displacementSet G (WithWordDist.ofGroup (A := T) 1) r).Finite := by
  let := homMulAction φ T
  have h1 : displacementSet G (WithWordDist.ofGroup (A := T) 1) r ⊆
      φ ⁻¹' {h | wordLength T h ≤ ⌊r⌋₊} := by
    intro g hg
    have h2 : wordDist T 1 (φ g * 1) ≤ r := hg
    rw [wordDist_def, inv_one, one_mul, mul_one] at h2
    exact Nat.le_floor h2
  refine (Finite.preimage' (finite_setOf_wordLength_le Fact.out hT _) fun h _ ↦ ?_).subset h1
  rcases (φ ⁻¹' {h}).eq_empty_or_nonempty with he | ⟨g, hg⟩
  · rw [he]; exact finite_empty
  refine ((toFinite (φ.ker : Set G)).image (g * ·)).subset fun a ha ↦ ⟨g⁻¹ * a, ?_, by simp⟩
  have hg' : φ g = h := hg
  have ha' : φ a = h := ha
  simp [MonoidHom.mem_ker, hg', ha']

omit [Fact (Subgroup.closure T = ⊤)] in
/-- If a homomorphism into a finitely generated group has finite kernel and an image of finite
index, then its domain is finitely generated. -/
theorem group_fg_of_finite_ker_of_finiteIndex_range [hH : Group.FG H] [Finite φ.ker]
    [φ.range.FiniteIndex] : Group.FG G := by
  obtain ⟨T, hT, hT'⟩ := Group.fg_iff.1 hH
  have := Fact.mk hT
  let := homMulAction φ T
  have := isIsometricSMul_hom φ (T := T)
  exact group_fg_of_finite_displacementSet (x := WithWordDist.ofGroup (A := T) 1) (exists_net_hom φ)
    (finite_displacementSet_hom φ hT')

/-- **A homomorphism with finite kernel and image of finite index is a quasi-isometry** for the word
metrics of all finite generating sets. -/
theorem exists_isQuasiIsometry_monoidHom [Finite φ.ker] [φ.range.FiniteIndex] {S : Set G}
    (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] (hT : T.Finite) :
    ∃ L C : ℝ, IsQuasiIsometry L C
      (fun g : WithWordDist S ↦ WithWordDist.ofGroup (A := T) (φ g.toGroup)) := by
  let := homMulAction φ T
  have := isIsometricSMul_hom φ (T := T)
  obtain ⟨L, C, h⟩ := exists_isQuasiIsometry_smul (x := WithWordDist.ofGroup (A := T) 1)
    (exists_net_hom φ) (finite_displacementSet_hom φ hT) hS
  refine ⟨L, C, ?_⟩
  have h2 : (fun g : WithWordDist S ↦ WithWordDist.ofGroup (A := T) (φ g.toGroup)) =
      fun g : WithWordDist S ↦ g.toGroup • WithWordDist.ofGroup (A := T) 1 := by
    ext g
    change φ g.toGroup = φ g.toGroup * 1
    simp
  rw [h2]
  exact h

/-- **A subgroup of finite index is quasi-isometric to the group**, by the inclusion. -/
theorem exists_isQuasiIsometry_subgroup (K : Subgroup H) [K.FiniteIndex] {S : Set K} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] (hT : T.Finite) :
    ∃ L C : ℝ, IsQuasiIsometry L C
      (fun g : WithWordDist S ↦ WithWordDist.ofGroup (A := T) (g.toGroup : H)) := by
  have : K.subtype.range.FiniteIndex := by rwa [K.range_subtype]
  have : Finite K.subtype.ker := by rw [K.ker_subtype]; infer_instance
  exact exists_isQuasiIsometry_monoidHom K.subtype hS hT

/-- A subgroup of finite index is quasi-isometric to the group. -/
theorem isQuasiIsometric_subgroup (K : Subgroup H) [K.FiniteIndex] {S : Set K} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] (hT : T.Finite) :
    IsQuasiIsometric (WithWordDist S) (WithWordDist T) :=
  let ⟨_, _, h⟩ := exists_isQuasiIsometry_subgroup K hS hT
  h.isQuasiIsometric

/-- Isomorphic finitely generated groups are quasi-isometric. -/
theorem isQuasiIsometric_mulEquiv (e : G ≃* H) {S : Set G} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] (hT : T.Finite) :
    IsQuasiIsometric (WithWordDist S) (WithWordDist T) := by
  have : (e : G →* H).range.FiniteIndex := by
    rw [MonoidHom.range_eq_top.2 e.surjective]; infer_instance
  have : Finite (e : G →* H).ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 e.injective]; infer_instance
  obtain ⟨_, _, h⟩ := exists_isQuasiIsometry_monoidHom (e : G →* H) hS hT
  exact h.isQuasiIsometric

end TopComb.QuasiIsometries
