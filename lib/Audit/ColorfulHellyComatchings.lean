import TopComb.ColorfulHelly.FractionalHelly
import TopComb.ColorfulHelly.HammingBalls
import TopComb.ColorfulHelly.Hypersurfaces
import TopComb.ColorfulHelly.Spheres

/-! # Axiom audit of the library: colorful Helly numbers and comatchings

Source: C. Pohoata, K. Yang, S. Zhang, *Colorful Helly via induced matchings*, arXiv:2501.17149.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/ColorfulHellyComatchings.lean`. The file imports only the modules of the results it checks,
not the root `TopComb`. -/

-- Theorem 1.1: `η ≤ 1 + τ`.
#check TopComb.ColorfulHelly.colorfulHellyNumber_le_comatchingNumber

/-- info: 'TopComb.ColorfulHelly.colorfulHellyNumber_le_comatchingNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.colorfulHellyNumber_le_comatchingNumber

-- Section 1: `τ' ∈ {τ - 1, τ}`.
#check TopComb.ColorfulHelly.comatchingNumberWithInter_eq_or

/-- info: 'TopComb.ColorfulHelly.comatchingNumberWithInter_eq_or' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.comatchingNumberWithInter_eq_or

-- Theorem 1.3: `η ≤ 1 + τ'`.
#check TopComb.ColorfulHelly.colorfulHellyNumber_le_comatchingNumberWithInter

/-- info: 'TopComb.ColorfulHelly.colorfulHellyNumber_le_comatchingNumberWithInter'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.colorfulHellyNumber_le_comatchingNumberWithInter

-- Theorem 1.3, the case `τ' = τ - 1`.
#check TopComb.ColorfulHelly.colorfulHellyNumber_eq_comatchingNumber

/-- info: 'TopComb.ColorfulHelly.colorfulHellyNumber_eq_comatchingNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.colorfulHellyNumber_eq_comatchingNumber

-- Section 3: the bound `η ≤ 1 + τ` is sharp.
#check TopComb.ColorfulHelly.colorfulHellyNumber_cubeFacets

/-- info: 'TopComb.ColorfulHelly.colorfulHellyNumber_cubeFacets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.colorfulHellyNumber_cubeFacets

-- Proposition 1.2: `η^∞ = η` for Noetherian families.
#check TopComb.ColorfulHelly.IsNoetherianFamily.infiniteColorfulHellyNumber_eq

/-- info: 'TopComb.ColorfulHelly.IsNoetherianFamily.infiniteColorfulHellyNumber_eq'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.IsNoetherianFamily.infiniteColorfulHellyNumber_eq

-- Examples for Proposition 1.2: finite sets and algebraic varieties.
#check TopComb.ColorfulHelly.isNoetherianFamily_of_finite

/-- info: 'TopComb.ColorfulHelly.isNoetherianFamily_of_finite' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.isNoetherianFamily_of_finite

#check TopComb.ColorfulHelly.isNoetherianFamily_varieties

/-- info: 'TopComb.ColorfulHelly.isNoetherianFamily_varieties' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.isNoetherianFamily_varieties

-- Corollary 1.4: a fractional Helly theorem.
#check TopComb.ColorfulHelly.exists_hasFractionalHelly_of_comatchingNumberWithInter_le

/-- info: 'TopComb.ColorfulHelly.exists_hasFractionalHelly_of_comatchingNumberWithInter_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.exists_hasFractionalHelly_of_comatchingNumberWithInter_le

-- Theorem 2.1, Proposition 2.2 and Section 3: spheres.
#check TopComb.ColorfulHelly.helly_numbers_spheres

/-- info: 'TopComb.ColorfulHelly.helly_numbers_spheres' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.helly_numbers_spheres

#check TopComb.ColorfulHelly.exists_sInter_nonempty_of_spheres

/-- info: 'TopComb.ColorfulHelly.exists_sInter_nonempty_of_spheres' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.exists_sInter_nonempty_of_spheres

-- Theorem 2.3 and Section 3: hypersurfaces over any field.
#check TopComb.ColorfulHelly.helly_numbers_hypersurfaces_le

/-- info: 'TopComb.ColorfulHelly.helly_numbers_hypersurfaces_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.helly_numbers_hypersurfaces_le

#check TopComb.ColorfulHelly.helly_numbers_hypersurfaces_eq

/-- info: 'TopComb.ColorfulHelly.helly_numbers_hypersurfaces_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.helly_numbers_hypersurfaces_eq

#check TopComb.ColorfulHelly.exists_transversal_zeros_eq_empty

/-- info: 'TopComb.ColorfulHelly.exists_transversal_zeros_eq_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.exists_transversal_zeros_eq_empty

-- Lemma 2.4 and Proposition 2.5: a colorful Carathéodory theorem for polynomials.
#check TopComb.ColorfulHelly.exists_norm_sub_lt

/-- info: 'TopComb.ColorfulHelly.exists_norm_sub_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.exists_norm_sub_lt

#check TopComb.ColorfulHelly.exists_transversal_mem_span

/-- info: 'TopComb.ColorfulHelly.exists_transversal_mem_span' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.exists_transversal_mem_span

-- Section 3: Hamming balls.
#check TopComb.ColorfulHelly.helly_numbers_hammingBalls_le

/-- info: 'TopComb.ColorfulHelly.helly_numbers_hammingBalls_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.helly_numbers_hammingBalls_le

#check TopComb.ColorfulHelly.helly_numbers_hammingBalls

/-- info: 'TopComb.ColorfulHelly.helly_numbers_hammingBalls' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHelly.helly_numbers_hammingBalls
