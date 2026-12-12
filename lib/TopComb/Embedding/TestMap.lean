module

public import TopComb.Embedding.Spaces
public import TopComb.Embedding.Constraint
public import TopComb.Index.Crosspolytope
public import TopComb.Index.Products.Hopf

@[expose] public section

/-!
# Test maps for spaces of almost-embeddings

The obstruction in Theorem 4.1 of arXiv:2010.11996. An equivariant family on a complex
extends to its ambient vector space by Tietze extension and averaging. The difference of
its values on the two scaled rows of a deleted-join point transforms by the required
characters. At a zero of the constraint map those rows lie in the complex.
-/

noncomputable section

open Topology

namespace TopComb.Embedding

open Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- An equivariant family on a simplicial complex extends to its ambient vector space.
The extension argument used in Theorem 4.1 of arXiv:2010.11996. -/
theorem exists_equivariant_extension {N d ℓ m : ℕ} (K : Cx N)
    (F : C(Sphere m × K.space, E d))
    (ho : ∀ y x, F (-y, x) = flipFirst d ℓ (F (y, x))) :
    ∃ G : C(Sphere m × (Fin (N + 1) → ℝ), E d),
      (∀ y x, G (-y, x) = flipFirst d ℓ (G (y, x))) ∧
      ∀ y (x : K.space), G (y, x.val) = F (y, x) := by
  let e : Sphere m × K.space → Sphere m × (Fin (N + 1) → ℝ) :=
    Prod.map id Subtype.val
  have he : IsClosedEmbedding e :=
    IsClosedEmbedding.id.prodMap K.isClosed_space.isClosedEmbedding_subtypeVal
  let f : C(Sphere m × K.space, Fin d → ℝ) :=
    ⟨fun z => WithLp.ofLp (F z), (PiLp.continuous_ofLp 2 _).comp F.continuous⟩
  obtain ⟨g, hg⟩ := f.exists_extension he
  let G₀ : C(Sphere m × (Fin (N + 1) → ℝ), E d) :=
    ⟨fun z => WithLp.toLp 2 (g z), (PiLp.continuous_toLp 2 _).comp g.continuous⟩
  have hG₀ (y : Sphere m) (x : K.space) : G₀ (y, x.val) = F (y, x) := by
    have h := DFunLike.congr_fun hg (y, x)
    exact congrArg (WithLp.toLp 2) h
  have hn : Continuous (fun z : Sphere m × (Fin (N + 1) → ℝ) => (-z.1, z.2)) := by
    have hneg : Continuous (fun y : Sphere m => -y) :=
      continuous_subtype_val.neg.subtype_mk _
    exact (hneg.comp continuous_fst).prodMk continuous_snd
  let G : C(Sphere m × (Fin (N + 1) → ℝ), E d) :=
    ⟨fun z => (1 / 2 : ℝ) • (G₀ z + flipFirst d ℓ (G₀ (-z.1, z.2))), by
      exact (G₀.continuous.add
        ((flipFirst d ℓ).continuous.comp (G₀.continuous.comp hn))).const_smul (1 / 2 : ℝ)⟩
  refine ⟨G, ?_, ?_⟩
  · intro y x
    change (1 / 2 : ℝ) • (G₀ (-y, x) + flipFirst d ℓ (G₀ (- -y, x))) =
      flipFirst d ℓ ((1 / 2 : ℝ) • (G₀ (y, x) + flipFirst d ℓ (G₀ (-y, x))))
    simp only [neg_neg, map_smul, map_add, flipFirst_flipFirst]
    rw [add_comm]
  · intro y x
    change (1 / 2 : ℝ) • (G₀ (y, x.val) + flipFirst d ℓ (G₀ (-y, x.val))) = _
    rw [hG₀, hG₀, ho, flipFirst_flipFirst]
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring

/-- Ramos's mixed-character zero theorem for the constraint and difference coordinates
of Theorem 4.1 of arXiv:2010.11996. -/
theorem exists_zero_constraint_difference {N d ℓ c m : ℕ} (hℓ : ℓ ≤ d)
    (hm : m + (N + 1) = d + c + 2) (hmℓ : m ≤ ℓ)
    (hbits : DisjointBits m (ℓ - m))
    (ψ : C(Sphere N, E (c + 1))) (hψ : ∀ x, ψ (-x) = -ψ x)
    (D : C(Sphere N × Sphere m, E d))
    (hDx : ∀ x y, D (-x, y) = -D (x, y))
    (hDy : ∀ x y, D (x, -y) = flipFirst d ℓ (D (x, y))) :
    ∃ x y, ψ x = 0 ∧ D (x, y) = 0 := by
  let A (z : Sphere N × Sphere m) : E ℓ :=
    WithLp.toLp 2 (fun i => D z ⟨i.val, i.isLt.trans_le hℓ⟩)
  let B (z : Sphere N × Sphere m) : E ((c + 1) + (d - ℓ)) :=
    WithLp.toLp 2 (Fin.append (fun i => ψ z.1 i)
      (fun i : Fin (d - ℓ) => D z ⟨ℓ + i.val, by omega⟩))
  have hA : Continuous A := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fun_prop
  have hB : Continuous B := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
          (ψ.continuous.comp continuous_fst)))
    · simpa only [Fin.append_right, Function.comp_def] using
        ((continuous_apply (⟨ℓ + j.val, by omega⟩ : Fin d)).comp
          ((PiLp.continuous_ofLp 2 _).comp D.continuous))
  let T (z : Sphere N × Sphere m) :
      E ℓ × E ((c + 1) + (d - ℓ)) × E 0 := (A z, B z, 0)
  have hT : Continuous T := hA.prodMk (hB.prodMk continuous_const)
  have h₁ (x : Sphere N) (y : Sphere m) :
      T (-x, y) = (-(T (x, y)).1, -(T (x, y)).2.1, (T (x, y)).2.2) := by
    apply Prod.ext
    · ext i
      simp [T, A, hDx]
    · apply Prod.ext
      · ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
          simp [T, B, hψ, hDx]
      · rfl
  have h₂ (x : Sphere N) (y : Sphere m) :
      T (x, -y) = (-(T (x, y)).1, (T (x, y)).2.1, -(T (x, y)).2.2) := by
    apply Prod.ext
    · ext i
      simp [T, A, hDy, i.isLt]
    · apply Prod.ext
      · ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [T, B]
        · simp [T, B, hDy]
      · simp [T]
  have hdim : N + m = ℓ + ((c + 1) + (d - ℓ)) + 0 := by omega
  have hb : (c + 1) + (d - ℓ) ≤ N := by omega
  have hdiff : N - ((c + 1) + (d - ℓ)) = ℓ - m := by omega
  obtain ⟨z, hz⟩ := ramos_mixed hdim hb (Nat.zero_le m)
    (show DisjointBits (N - ((c + 1) + (d - ℓ))) (m - 0) from
      by simpa only [hdiff, Nat.sub_zero] using hbits.symm) T hT h₁ h₂
  have hAz : A z = 0 := congrArg Prod.fst hz
  have hBz : B z = 0 := congrArg (fun w => w.2.1) hz
  refine ⟨z.1, z.2, ?_, ?_⟩
  · ext i
    have hi := congrArg (fun v : E ((c + 1) + (d - ℓ)) => v (Fin.castAdd (d - ℓ) i)) hBz
    simpa [B] using hi
  · ext i
    by_cases hi : i.val < ℓ
    · have h := congrArg (fun v : E ℓ => v ⟨i.val, hi⟩) hAz
      simpa [A] using h
    · have hj : i.val - ℓ < d - ℓ := by omega
      have h := congrArg (fun v : E ((c + 1) + (d - ℓ)) =>
        v (Fin.natAdd (c + 1) ⟨i.val - ℓ, hj⟩)) hBz
      have heq : (⟨ℓ + (i.val - ℓ), by omega⟩ : Fin d) = i := by
        apply Fin.ext
        dsimp
        omega
      simp only [B, Fin.append_right, PiLp.zero_apply] at h
      simpa only [heq, PiLp.zero_apply] using h

/-- The test-map obstruction for almost-embedding spaces (Theorem 4.1 of
arXiv:2010.11996), with the intended constraint target `ℝ^(c+1)`. -/
theorem aemb_coindex_obstruction {N d ℓ c m : ℕ} (K : Cx N) (hℓ : ℓ ≤ d)
    (hm : m + (N + 1) = d + c + 2) (hmℓ : m ≤ ℓ)
    (hbits : DisjointBits m (ℓ - m))
    (Ψ : C(↥(J 2 N), E (c + 1)))
    (hodd : ∀ z, Ψ (deletedJoinSwap z) = -Ψ z)
    (hzero : ∀ z, Ψ z = 0 →
      tw z.val 0 = 1 / 2 ∧ tw z.val 1 = 1 / 2 ∧
      (2 : ℝ) • z.val 0 ∈ K.space ∧ (2 : ℝ) • z.val 1 ∈ K.space) :
    ¬ CoindexGE (aembFlip K d ℓ) m := by
  intro hco
  obtain ⟨F, hFo, hF⟩ := (coindexGE_aemb_iff K).mp hco
  obtain ⟨G, hGo, hG⟩ := exists_equivariant_extension K F hFo
  let ψ : C(Sphere N, E (c + 1)) := Ψ.comp (sphereToDeletedJoin N)
  have hswap (x : Sphere N) :
      sphereToDeletedJoin N (-x) = deletedJoinSwap (sphereToDeletedJoin N x) :=
    Subtype.ext (sphereToDeletedJoin_neg N x)
  have hψ (x : Sphere N) : ψ (-x) = -ψ x := by
    change Ψ (sphereToDeletedJoin N (-x)) = -Ψ (sphereToDeletedJoin N x)
    rw [hswap, hodd]
  have hrow (i : Fin 2) : Continuous (fun z : Sphere N × Sphere m =>
      (sphereToDeletedJoin N z.1).val i) :=
    ((continuous_apply i).comp continuous_subtype_val).comp
      ((sphereToDeletedJoin N).continuous.comp continuous_fst)
  let D : C(Sphere N × Sphere m, E d) :=
    ⟨fun z => G (z.2, (2 : ℝ) • (sphereToDeletedJoin N z.1).val 0) -
      G (z.2, (2 : ℝ) • (sphereToDeletedJoin N z.1).val 1), by
        exact (G.continuous.comp (continuous_snd.prodMk ((hrow 0).const_smul (2 : ℝ)))).sub
          (G.continuous.comp (continuous_snd.prodMk ((hrow 1).const_smul (2 : ℝ))))⟩
  have hDx (x : Sphere N) (y : Sphere m) : D (-x, y) = -D (x, y) := by
    simp [D, hswap, neg_sub]
  have hDy (x : Sphere N) (y : Sphere m) :
      D (x, -y) = flipFirst d ℓ (D (x, y)) := by
    simp only [D, ContinuousMap.coe_mk, hGo, map_sub]
  obtain ⟨x, y, hx, hD⟩ := exists_zero_constraint_difference hℓ hm hmℓ hbits ψ hψ D hDx hDy
  let z := sphereToDeletedJoin N x
  obtain ⟨_, _, hK₀, hK₁⟩ := hzero z hx
  let u : K.space := ⟨(2 : ℝ) • z.val 0, hK₀⟩
  let v : K.space := ⟨(2 : ℝ) • z.val 1, hK₁⟩
  have hdisj : Disjoint (supp u.val) (supp v.val) := by
    change Disjoint (supp ((2 : ℝ) • z.val 0)) (supp ((2 : ℝ) • z.val 1))
    rw [supp_smul (by norm_num), supp_smul (by norm_num)]
    exact z.property.2.2 0 1 (by decide)
  apply hF y u v hdisj
  change G (y, u.val) - G (y, v.val) = 0 at hD
  rw [hG, hG] at hD
  exact sub_eq_zero.mp hD

/-- A coloring of the nonface Kneser graph bounds the coindex of the almost-embedding
space, as in Theorem 1.5 of arXiv:2010.11996. -/
theorem aemb_coindex_obstruction_of_coloring {N d ℓ c m : ℕ} (K : Cx N)
    (hc : (kneserGraph K.nonfaces).Colorable c) (hℓ : ℓ ≤ d)
    (hm : m + (N + 1) = d + c + 2) (hmℓ : m ≤ ℓ)
    (hbits : DisjointBits m (ℓ - m)) : ¬ CoindexGE (aembFlip K d ℓ) m := by
  obtain ⟨Ψ, hodd, hzero⟩ := exists_constraint_map K hc
  exact aemb_coindex_obstruction K hℓ hm hmℓ hbits Ψ hodd hzero

/-- The embedding-space form of the coloring obstruction in Theorem 1.5 of
arXiv:2010.11996. -/
theorem emb_coindex_obstruction_of_coloring {N d ℓ c m : ℕ} (K : Cx N)
    (hc : (kneserGraph K.nonfaces).Colorable c) (hℓ : ℓ ≤ d)
    (hm : m + (N + 1) = d + c + 2) (hmℓ : m ≤ ℓ)
    (hbits : DisjointBits m (ℓ - m)) : ¬ CoindexGE (embFlip K.space d ℓ) m := by
  intro h
  exact aemb_coindex_obstruction_of_coloring K hc hℓ hm hmℓ hbits
    (coindexGE_aemb_of_emb K h)

end TopComb.Embedding
