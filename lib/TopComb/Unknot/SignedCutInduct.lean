module

public import TopComb.Unknot.SignedCutBall

@[expose] public section

/-!
# Lemma 1: the induction on the zero vertices

The proof of Lemma 1 (signed cuts) inducts on `m` and, for fixed `m`, on the number of zero
vertices. At a zero vertex `v`, change the value of `h` at `v` from `0` to `1`: the result is the
signed function `h₁` of `(C, A₁)`, where `A₁ = |T|_{A \ {v}}|` is spanned by the other vertices in
`A` (still full, and in the base). The **star exchange** (`SignedCutExchangeStmt m`) passes from
the ball `{h₁ ≥ 0}` to the ball `{h ≥ 0}`; its proof uses Lemma 1 in dimension `m - 1` on
the link sphere of `v`.

* `isFullSub_restrict`: the subcomplex spanned by the vertices in a set is full.
* `exists_isSignedFn`: signed functions exist on finite triangulations.
* `signedCutSphereStmt_of_exchange`: the induction on the zero vertices, from the base case
  `signedCutSphere_of_noZero` and the star exchange.
* `signedCutSphereStmt_all`, `signedCutBallStmt_of_exchange`: Lemma 1 in all dimensions, for
  spheres and balls, from the star exchange with Lemma 1 one dimension lower.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb

variable {s m : ℕ} {T : SimplicialComplex ℝ (Fin s → ℝ)}

/-- The star exchange at a zero vertex `v` (Lemma 1, induction step): if the signed function of
`(C, A₁)`, with `A₁` spanned by the vertices of `A` other than `v`, cuts out a ball, so does the
signed function of `(C, A)`. -/
def SignedCutExchangeStmt (m : ℕ) : Prop :=
  ∀ (s : ℕ) (M C B A : Set (Fin s → ℝ)) (T : SimplicialComplex ℝ (Fin s → ℝ))
    (h h₁ : (Fin s → ℝ) → ℝ) (v : Fin s → ℝ),
    IsPLSphere m M → Triangulates T M → IsPLCone C B → C ⊆ M → DimLE C ((m : ℤ) - 1) →
    A ⊆ B → IsFullSub C T → IsFullSub A T → IsSignedFn T C A h → v ∈ T.vertices → v ∈ A →
    IsSignedFn T C (T.restrict (A \ {v})).space h₁ →
    IsSublevelBall m M (fun x => -h₁ x) 0 → IsSublevelBall m M (fun x => -h x) 0

/-- A vertex in the span of the vertices in `X` lies in `X`. -/
theorem mem_of_mem_restrict_space {X : Set (Fin s → ℝ)} {v : Fin s → ℝ} (hv : v ∈ T.vertices)
    (hvX : v ∈ (T.restrict X).space) : v ∈ X := by
  obtain ⟨ρ, hρ, hvρ⟩ := SimplicialComplex.mem_space_iff.1 hvX
  obtain ⟨hρT, hρX⟩ := SimplicialComplex.mem_restrict_faces.1 hρ
  exact hρX ((T.vertex_mem_convexHull_iff hv hρT).1 hvρ)

/-- **The span of the vertices in a set is a full subcomplex.** -/
theorem isFullSub_restrict (hT : T.faces.Finite) (X : Set (Fin s → ℝ)) :
    IsFullSub (T.restrict X).space T := by
  classical
  refine ⟨T.restrict X, ⟨hT.subset fun t ht => (SimplicialComplex.mem_restrict_faces.1 ht).1, rfl⟩,
    SimplicialComplex.restrict_le, fun σ hσ y hyσ hyJ => ?_⟩
  obtain ⟨ρ, hρ, hyρ⟩ := SimplicialComplex.mem_space_iff.1 hyJ
  obtain ⟨hρT, -⟩ := SimplicialComplex.mem_restrict_faces.1 hρ
  have hy := T.inter_subset_convexHull hσ hρT ⟨hyσ, hyρ⟩
  set τ := σ.filter (· ∈ (T.restrict X).space)
  have hρτ : (σ : Set (Fin s → ℝ)) ∩ ρ ⊆ τ := fun v ⟨hvσ, hvρ⟩ =>
    Finset.mem_filter.2 ⟨hvσ, (T.restrict X).subset_space hρ hvρ⟩
  have hyτ : y ∈ convexHull ℝ (τ : Set (Fin s → ℝ)) := convexHull_mono hρτ hy
  have hτne : τ.Nonempty := by
    rcases τ.eq_empty_or_nonempty with he | hne
    · rw [he] at hyτ
      simp at hyτ
    · exact hne
  refine ⟨τ, SimplicialComplex.mem_restrict_faces.2
    ⟨T.down_closed hσ (Finset.filter_subset _ _) hτne, fun v hv => ?_⟩,
    Finset.filter_subset _ _, hyτ, fun v hv hvJ => Finset.mem_filter.2 ⟨hv, hvJ⟩⟩
  obtain ⟨hvσ, hvJ⟩ := Finset.mem_filter.1 hv
  exact mem_of_mem_restrict_space (mem_vertices_of_mem_face hσ hvσ) hvJ

/-- Signed functions exist on finite triangulations. -/
theorem exists_isSignedFn (hT : T.faces.Finite) (C A : Set (Fin s → ℝ)) :
    ∃ h, IsSignedFn T C A h := by
  classical
  have : Finite T.faces := hT.to_subtype
  obtain ⟨h, -, hv, ha⟩ := SimplicialComplex.exists_continuousOn_simplexwise_affine T
    (locallyFinite_of_finite _) fun v => if v ∈ A then (0 : ℝ) else if v ∈ C then 1 else -1
  refine ⟨h, fun t ht => ?_, fun v hv' => hv hv'⟩
  obtain ⟨g, -, hg⟩ := ha t ht
  exact ⟨g.toAffineMap, hg⟩

/-- Lemma 1 in dimension `0` holds vacuously: an embedded cone has dimension `≥ 0`. -/
theorem signedCutSphereStmt_zero : SignedCutSphereStmt 0 :=
  fun _ _ _ _ _ _ _ _ _ hcone _ hdim => absurd (pos_of_isPLCone_of_dimLE hcone hdim) (lt_irrefl 0)

/-- **The induction on the zero vertices**: Lemma 1 for `m`-spheres from the star exchange. -/
theorem signedCutSphereStmt_of_exchange (hX : SignedCutExchangeStmt m) :
    SignedCutSphereStmt m := by
  intro s M C B A T h hM hT hcone hCM hdim hAB hC hA hh
  refine ⟨?_, fun x hx => hh.pos_of_mem hC hA hx.1 hx.2⟩
  have hVf := finite_vertices hT.1
  suffices key : ∀ n, ∀ (A : Set (Fin s → ℝ)) (h : (Fin s → ℝ) → ℝ), A ⊆ B → IsFullSub A T →
      IsSignedFn T C A h → (T.vertices ∩ A).ncard = n →
      IsSublevelBall m M (fun x => -h x) 0 from key _ A h hAB hA hh rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A h hAB hA hh hn
    by_cases hz : ∀ v ∈ T.vertices, v ∉ A
    · exact (signedCutSphere_of_noZero hM hT hcone hCM hdim hC hA hh hz).1
    push Not at hz
    obtain ⟨v, hvT, hvA⟩ := hz
    set A₁ := (T.restrict (A \ {v})).space
    obtain ⟨h₁, hh₁⟩ := exists_isSignedFn hT.1 C A₁
    have hA₁A : A₁ ⊆ A := fun x hx => by
      obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨hρT, hρX⟩ := SimplicialComplex.mem_restrict_faces.1 hρ
      exact hA.convexHull_subset hρT subset_rfl (fun w hw => (hρX hw).1) hxρ
    have hcnt : T.vertices ∩ A₁ = (T.vertices ∩ A) \ {v} := by
      ext w
      constructor
      · rintro ⟨hwT, hwA₁⟩
        have := mem_of_mem_restrict_space hwT hwA₁
        exact ⟨⟨hwT, this.1⟩, this.2⟩
      · rintro ⟨⟨hwT, hwA⟩, hwv⟩
        refine ⟨hwT, SimplicialComplex.mem_space_iff.2 ⟨{w},
          SimplicialComplex.mem_restrict_faces.2 ⟨hwT, ?_⟩, subset_convexHull ℝ _ (by simp)⟩⟩
        rw [Finset.coe_singleton]
        exact Set.singleton_subset_iff.2 ⟨hwA, hwv⟩
    have hlt : (T.vertices ∩ A₁).ncard < n := by
      rw [hcnt, ← hn]
      exact Set.ncard_sdiff_singleton_lt_of_mem ⟨hvT, hvA⟩ (hVf.subset inter_subset_left)
    exact hX s M C B A T h h₁ v hM hT hcone hCM hdim hAB hC hA hh hvT hvA hh₁
      (ih _ hlt A₁ h₁ (hA₁A.trans hAB) (isFullSub_restrict hT.1 _) hh₁ rfl)

/-- **Lemma 1 for spheres in all dimensions**, from the star exchange with Lemma 1 one dimension
lower. -/
theorem signedCutSphereStmt_all
    (hX : ∀ m, SignedCutSphereStmt m → SignedCutExchangeStmt (m + 1)) :
    ∀ m, SignedCutSphereStmt m
  | 0 => signedCutSphereStmt_zero
  | m + 1 => signedCutSphereStmt_of_exchange (hX m (signedCutSphereStmt_all hX m))

/-- **Lemma 1 for balls**, from the star exchange with Lemma 1 one dimension lower. -/
theorem signedCutBallStmt_of_exchange
    (hX : ∀ m, SignedCutSphereStmt m → SignedCutExchangeStmt (m + 1)) : SignedCutBallStmt :=
  signedCutBallStmt_of_sphere (signedCutSphereStmt_all hX)

end TopComb
