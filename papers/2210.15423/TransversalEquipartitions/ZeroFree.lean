module

public import TransversalEquipartitions.TransverseMapWalsh
public import TransversalEquipartitions.Proposition65

/-!
# A zero-free map for two copies of the reduced regular representation

Write each point of the sphere as `(a, b, z, v) ∈ ℝ² × ℂ × ℝ^e`. For a pair of points,
take the Walsh coordinates at `{0}` and `{1}` to be their respective pairs `(a, b)`.
The two coordinates at `{0, 1}` are the real and imaginary parts of the product of the
complex coordinates. The extra summands record the two vectors `v`.
If all the linear coordinates vanish, both complex numbers have modulus one.
-/

@[expose] public section

noncomputable section

open TopComb.Dihedral TopComb.MassPartition

namespace TransversalEquipartitions

variable {e : ℕ}

private def complexProductMap (x : Amb (3 + e)) : Crd 2 e :=
  let u := fun i j => x i (uIdx 3 e j)
  (![![u 0 0, u 1 0, u 0 2 * u 1 2 - u 0 3 * u 1 3],
     ![u 0 1, u 1 1, u 0 2 * u 1 3 + u 0 3 * u 1 2]],
    fun i k => x i (vIdx 3 e k))

private theorem continuous_complexProductMap : Continuous (complexProductMap (e := e)) := by
  apply Continuous.prodMk
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · exact continuous_pi fun i => continuous_pi fun k => by fun_prop

private theorem complexProductMap_neg (x : Amb (3 + e)) (i : Fin 2) :
    complexProductMap (ambNeg (3 + e) i x) = crdNeg 2 e i (complexProductMap x) := by
  ext j k
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [complexProductMap, crdNeg_apply, ambNeg_apply, walshSet] <;> ring
  · by_cases h : j = i
    · subst j
      simp [complexProductMap, crdNeg_apply, ambNeg_apply]
    · simp [complexProductMap, crdNeg_apply, ambNeg_apply, h]

private theorem complexProductMap_swap (x : Amb (3 + e)) :
    complexProductMap (ambSwap (3 + e) x) = crdSwap 2 e (complexProductMap x) := by
  ext j k
  · fin_cases j <;> fin_cases k <;>
      simp [complexProductMap, crdSwap_apply, ambSwap_apply, swap3,
        show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] <;> ring
  · rfl

private theorem complexProductMap_ne (p : Pt (3 + e)) :
    complexProductMap (pointsAmbient p) ≠ 0 := by
  intro h
  let x := pointsAmbient p
  let u := fun i j => x i (uIdx 3 e j)
  have hv (i : Fin 2) (k : Fin e) : x i (vIdx 3 e k) = 0 :=
    congrFun (congrFun (congrArg Prod.snd h) i) k
  have hunit (i : Fin 2) : u i 2 ^ 2 + u i 3 ^ 2 = 1 := by
    have ha : u i 0 = 0 := by
      fin_cases i
      · exact congrFun (congrFun (congrArg Prod.fst h) 0) 0
      · exact congrFun (congrFun (congrArg Prod.fst h) 0) 1
    have hb : u i 1 = 0 := by
      fin_cases i
      · exact congrFun (congrFun (congrArg Prod.fst h) 1) 0
      · exact congrFun (congrFun (congrArg Prod.fst h) 1) 1
    have hn : ‖x i‖ = 1 := by simp [x, pointsAmbient]
    have hu := uNorm_sq_add (c := 3) (e := e) (x i)
    rw [uNorm, Real.sq_sqrt (by positivity), Fin.sum_univ_four, hn] at hu
    unfold u at ha hb ⊢
    simpa [hv, ha, hb] using hu
  have hr : u 0 2 * u 1 2 - u 0 3 * u 1 3 = 0 := congrFun (congrFun (congrArg Prod.fst h) 0) 2
  have hi : u 0 2 * u 1 3 + u 0 3 * u 1 2 = 0 := congrFun (congrFun (congrArg Prod.fst h) 1) 2
  have he : (u 0 2 * u 1 2 - u 0 3 * u 1 3) ^ 2 + (u 0 2 * u 1 3 + u 0 3 * u 1 2) ^ 2 =
      (u 0 2 ^ 2 + u 0 3 ^ 2) * (u 1 2 ^ 2 + u 1 3 ^ 2) := by ring
  norm_num [hr, hi, hunit] at he

/-- A zero-free `D₄`-map on `(S^{3 + e})²` for `m = 2` whose join satisfies the regularity
hypotheses of Proposition 6.5 with the two extra `ℝ^e` summands. -/
theorem exists_zero_free_two (e : ℕ) :
    ∃ (f : Pt (3 + e) → Fin 2 → (Fin 2 → ZMod 2) → ℝ) (g : Pt (3 + e) → Fin 2 → Fin e → ℝ),
      IsD4Map f g ∧ (∀ x, x ∉ zeroSet f g) ∧ joinZeros f g = ∅ ∧
      (∀ z ∈ joinSkeleton (3 + e), joinMap f g z ≠ 0) ∧ (joinZeros f g).Finite ∧
      IsLocalHomeomorphOn (fun z : {z : Amb (3 + e) // jn z = 1} => joinMap f g z)
        {z | joinMap f g z = 0} ∧ ¬ ∃ k, Odd k ∧ (joinZeros f g).ncard = 8 * k := by
  let f := productMapF (complexProductMap (e := e))
  let g := productMapG (complexProductMap (e := e))
  have hfg : IsD4Map f g := isD4Map_productMaps continuous_complexProductMap
    ⟨fun _ x => complexProductMap_neg x 0, fun _ x => complexProductMap_neg x 1,
      fun _ x => complexProductMap_swap x⟩
  have hne (x) : x ∉ zeroSet f g := by
    rw [← coordMap_eq_zero_iff hfg.sum_eq_zero, coordMap_productMaps]
    exact complexProductMap_ne x
  have hj (z : Amb (3 + e)) (hz : jn z = 1) : joinMap f g z ≠ 0 := fun h =>
    hne (ptOf z) ((joinMap_eq_zero_iff hfg.sum_eq_zero hz).mp h).2
  have he : joinZeros f g = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hj z hz.1 hz.2
  refine ⟨f, g, hfg, hne, he, fun z hz => hj z hz.1, by simp [he],
    fun z hz => (hj z z.2 hz).elim, ?_⟩
  rintro ⟨k, ⟨l, hl⟩, hk⟩
  rw [he, Set.ncard_empty] at hk
  omega

/-- The hypotheses of Proposition 6.5 of arXiv:2210.15423 at `s = 1` allow an empty zero set. -/
theorem counterexample_6_5 :
    ∃ (f : Pt 3 → Fin 2 → (Fin 2 → ZMod 2) → ℝ) (g : Pt 3 → Fin 2 → Fin 0 → ℝ),
      IsD4Map f g ∧ ¬ IsShielded f ∧ joinZeros f g = ∅ ∧
      (∀ z ∈ joinSkeleton 3, joinMap f g z ≠ 0) ∧ (joinZeros f g).Finite ∧
      IsLocalHomeomorphOn (fun z : {z : Amb 3 // jn z = 1} => joinMap f g z)
        {z | joinMap f g z = 0} ∧ ¬ ∃ k, Odd k ∧ (joinZeros f g).ncard = 8 * k := by
  obtain ⟨f, g, h, _, he, hs, hf, hl, hn⟩ := exists_zero_free_two 0
  refine ⟨f, g, h, ?_, he, hs, hf, hl, hn⟩
  exact fun hsh => hn (proposition_6_5_shielded (s := 1) le_rfl rfl rfl h hsh hs hf hl)

end TransversalEquipartitions
