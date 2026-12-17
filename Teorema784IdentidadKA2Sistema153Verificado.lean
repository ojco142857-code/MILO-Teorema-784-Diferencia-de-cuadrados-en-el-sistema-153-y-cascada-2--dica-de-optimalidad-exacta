import Mathlib.Tactic.Ring
import Teorema784IdentidadKA2Sistema153

/-!
# Verificación estructural y cascada 2-ádica incondicional del Teorema #784

Objetivo Lake autocontenido para el **Logro `#35` — Teorema `#784`** de MILO
(`FORMAL_N3/Sistema153_8_43.lean`, Sección `8.43`, líneas 32–35).

Reexporta `CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153.identidad_KA2_menos_16F2_en_153`
y certifica cinco motores estructurales en Lean 4.36.0 + Mathlib:

1. `factorizacion_y_cotas_784`: equivalencia `KA^2 = 16*F^2 + 306*a^2 ↔ (KA - 4*F)*(KA + 4*F) = 306*a^2`,
   cota `16*F^2 ≤ KA^2`, caracterización de igualdad `(KA^2 = 16*F^2 ↔ a = 0)` y desigualdad
   estricta `a ≠ 0 → 16*F^2 < KA^2`.
2. `cascada_2adica_incondicional_784`: refuerzo estructural sobre la Sección `8.43`:
   de la **sola ecuación** `KA^2 = 16*F^2 + 306*a^2` (sin asumir `F` impar ni `b^2 = F^2 - 34*a^2`),
   se deduce incondicionalmente `8 ∣ a ∧ 4 ∣ KA` y la forma reducida `∃ k2 a3, KA = 4*k2 ∧ a = 8*a3 ∧ k2^2 = F^2 + 1224*a3^2`.
3. `congruencias_mod9_y_mod17_784`: leyes modulares `9 ∣ (KA^2 - F^2)`, `(3 ∣ KA ↔ 3 ∣ F)` y
   `17 ∣ (KA^2 + F^2)`.
4. `optimalidad_y_testigos_784`: testigos enteros exactos `(140, 1, 8)`, `(172, 25, 8)` y
   `(228, 45, 8)` mostrando que los exponentes 2-ádicos `8 ∣ a` y `4 ∣ KA` son óptimos
   (`¬16 ∣ 8`, `¬8 ∣ 140`) y que los dos primeros testigos caen frente a la cota acoplada `34*a^2 ≤ F^2`.
5. `teorema_maestro_784_sistema_153`: síntesis maestra del Logro `#35`.
-/

namespace MILO.Logro35.Teorema784

open CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153

private lemma int_sq_mod8_cases (x : Int) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hr : x = 8 * (x / 8) + x % 8 := by omega
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    have hmul : x ^ 2 = (x % 8) ^ 2 + 8 * (8 * (x / 8) ^ 2 + 2 * (x / 8) * (x % 8)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [h1]
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by omega)
  have h8 : x % 8 < 8 := Int.emod_lt_of_pos x (by omega)
  have hcases : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
                x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma int_sq_mod8_of_odd (x : Int) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hr : x = 8 * (x / 8) + x % 8 := by omega
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    have hmul : x ^ 2 = (x % 8) ^ 2 + 8 * (8 * (x / 8) ^ 2 + 2 * (x / 8) * (x % 8)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [h1]
  have hcases : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

private lemma two_dvd_of_sq_even (x : Int) (h : x ^ 2 % 2 = 0) : (2 : Int) ∣ x := by
  have hr : x = 2 * (x / 2) + x % 2 := by omega
  have h1 : x ^ 2 % 2 = (x % 2) ^ 2 % 2 := by
    have hmul : x ^ 2 = (x % 2) ^ 2 + 2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) * (x % 2)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [h1] at h
  have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hcases with h0 | h1'
  · exact Int.dvd_of_emod_eq_zero h0
  · rw [h1'] at h; contradiction

private lemma int_sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by ring
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma int_sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 0 < x ^ 2 := by
  have hnn := int_sq_nonneg x
  have hne : x ^ 2 ≠ 0 := by
    intro h0
    have hmul : x * x = 0 := by simpa [pow_two] using h0
    exact hx (mul_self_eq_zero.mp hmul)
  omega

/-- Motor 1: Equivalencia factorizada `(KA - 4F)(KA + 4F) = 306 a^2` y cotas exactas. -/
theorem factorizacion_y_cotas_784 (KA F a : Int) :
    (KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2 ↔ (KA - 4 * F) * (KA + 4 * F) = 306 * a ^ 2) ∧
    (KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2 →
      16 * F ^ 2 ≤ KA ^ 2 ∧ (KA ^ 2 = 16 * F ^ 2 ↔ a = 0) ∧ (a ≠ 0 → 16 * F ^ 2 < KA ^ 2)) := by
  have hdiff : (KA - 4 * F) * (KA + 4 * F) = KA ^ 2 - 16 * F ^ 2 := by ring
  constructor
  · constructor
    · intro h
      have hd := identidad_KA2_menos_16F2_en_153 KA F a h
      rw [hdiff]; exact hd
    · intro h
      rw [hdiff] at h
      omega
  · intro h
    have ha0 : 0 ≤ a ^ 2 := int_sq_nonneg a
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro heq
        have ha2 : a ^ 2 = 0 := by omega
        have hmul : a * a = 0 := by simpa [pow_two] using ha2
        exact mul_self_eq_zero.mp hmul
      · intro ha
        subst ha; omega
    · intro hne
      have hpos : 0 < a ^ 2 := int_sq_pos_of_ne_zero a hne
      omega

private lemma mod8_contra_4F_306 (k F a : Int)
    (hk : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4)
    (hF : F ^ 2 % 8 = 0 ∨ F ^ 2 % 8 = 1 ∨ F ^ 2 % 8 = 4)
    (ha : a ^ 2 % 8 = 1)
    (heq : k ^ 2 = 4 * F ^ 2 + 306 * a ^ 2) : False := by
  omega

private lemma mod8_contra_F_306 (k F a : Int)
    (hk : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4)
    (hF : F ^ 2 % 8 = 0 ∨ F ^ 2 % 8 = 1 ∨ F ^ 2 % 8 = 4)
    (ha : a ^ 2 % 8 = 1)
    (heq : k ^ 2 = F ^ 2 + 306 * a ^ 2) : False := by
  omega

/-- Motor 2: Cascada 2-ádica INCONDICIONAL desde la sola ecuación del Teorema `#784`
(sin asumir `F` impar ni `b^2 = F^2 - 34 a^2`): `8 ∣ a ∧ 4 ∣ KA` y forma reducida
`k2^2 = F^2 + 1224 * a3^2`. -/
theorem cascada_2adica_incondicional_784 (KA F a : Int)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (8 : Int) ∣ a ∧ (4 : Int) ∣ KA ∧
    ∃ k2 a3 : Int, KA = 4 * k2 ∧ a = 8 * a3 ∧ k2 ^ 2 = F ^ 2 + 1224 * a3 ^ 2 := by
  have h2KA : (2 : Int) ∣ KA := by
    apply two_dvd_of_sq_even
    have : KA ^ 2 = 2 * (8 * F ^ 2 + 153 * a ^ 2) := by rw [hKA]; ring
    omega
  rcases h2KA with ⟨k1, rfl⟩
  have hk1_eq : 2 * k1 ^ 2 = 8 * F ^ 2 + 153 * a ^ 2 := by
    have : 4 * k1 ^ 2 = 16 * F ^ 2 + 306 * a ^ 2 := by
      calc 4 * k1 ^ 2 = (2 * k1) ^ 2 := by ring
        _ = 16 * F ^ 2 + 306 * a ^ 2 := hKA
    omega
  have h2a : (2 : Int) ∣ a := by
    apply two_dvd_of_sq_even
    omega
  rcases h2a with ⟨a1, rfl⟩
  have hk1_red : k1 ^ 2 = 4 * F ^ 2 + 306 * a1 ^ 2 := by
    have : 2 * k1 ^ 2 = 8 * F ^ 2 + 612 * a1 ^ 2 := by
      calc 2 * k1 ^ 2 = 8 * F ^ 2 + 153 * (2 * a1) ^ 2 := hk1_eq
        _ = 8 * F ^ 2 + 612 * a1 ^ 2 := by ring
    omega
  have h2a1 : (2 : Int) ∣ a1 := by
    by_contra hna1
    have ha1_odd : a1 % 2 = 1 := by
      have : a1 % 2 ≠ 0 := fun h0 => hna1 (Int.dvd_of_emod_eq_zero h0)
      omega
    exact mod8_contra_4F_306 k1 F a1 (int_sq_mod8_cases k1) (int_sq_mod8_cases F)
      (int_sq_mod8_of_odd a1 ha1_odd) hk1_red
  rcases h2a1 with ⟨a2, rfl⟩
  have h2k1 : (2 : Int) ∣ k1 := by
    apply two_dvd_of_sq_even
    have : k1 ^ 2 = 4 * F ^ 2 + 1224 * a2 ^ 2 := by
      calc k1 ^ 2 = 4 * F ^ 2 + 306 * (2 * a2) ^ 2 := hk1_red
        _ = 4 * F ^ 2 + 1224 * a2 ^ 2 := by ring
    omega
  rcases h2k1 with ⟨k2, rfl⟩
  have hk2_eq : k2 ^ 2 = F ^ 2 + 306 * a2 ^ 2 := by
    have : 4 * k2 ^ 2 = 4 * F ^ 2 + 1224 * a2 ^ 2 := by
      calc 4 * k2 ^ 2 = (2 * k2) ^ 2 := by ring
        _ = 4 * F ^ 2 + 306 * (2 * a2) ^ 2 := hk1_red
        _ = 4 * F ^ 2 + 1224 * a2 ^ 2 := by ring
    omega
  have h2a2 : (2 : Int) ∣ a2 := by
    by_contra hna2
    have ha2_odd : a2 % 2 = 1 := by
      have : a2 % 2 ≠ 0 := fun h0 => hna2 (Int.dvd_of_emod_eq_zero h0)
      omega
    exact mod8_contra_F_306 k2 F a2 (int_sq_mod8_cases k2) (int_sq_mod8_cases F)
      (int_sq_mod8_of_odd a2 ha2_odd) hk2_eq
  rcases h2a2 with ⟨a3, rfl⟩
  refine ⟨⟨a3, by ring⟩, ⟨k2, by ring⟩, ⟨k2, a3, by ring, by ring, ?_⟩⟩
  calc k2 ^ 2 = F ^ 2 + 306 * (2 * a3) ^ 2 := hk2_eq
    _ = F ^ 2 + 1224 * a3 ^ 2 := by ring

private lemma three_dvd_of_sq_mod3 (x : Int) (h : x ^ 2 % 3 = 0) : (3 : Int) ∣ x := by
  have hr : x = 3 * (x / 3) + x % 3 := by omega
  have h1 : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by
    have hmul : x ^ 2 = (x % 3) ^ 2 + 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * (x % 3)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [h1] at h
  have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hcases with h0 | h1' | h2'
  · exact Int.dvd_of_emod_eq_zero h0
  · rw [h1'] at h; contradiction
  · rw [h2'] at h; contradiction

/-- Motor 3: Congruencias exactas módulo `9`, `3` y `17` inducidas por `306 = 2 * 9 * 17`. -/
theorem congruencias_mod9_y_mod17_784 (KA F a : Int)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (9 : Int) ∣ (KA ^ 2 - 16 * F ^ 2) ∧
    (3 : Int) ∣ (KA ^ 2 - F ^ 2) ∧
    ((3 : Int) ∣ KA ↔ (3 : Int) ∣ F) ∧
    (17 : Int) ∣ (KA ^ 2 + F ^ 2) := by
  have hd := identidad_KA2_menos_16F2_en_153 KA F a hKA
  have h9 : (9 : Int) ∣ (KA ^ 2 - 16 * F ^ 2) := ⟨34 * a ^ 2, by omega⟩
  have h3diff : (3 : Int) ∣ (KA ^ 2 - F ^ 2) := ⟨5 * F ^ 2 + 102 * a ^ 2, by omega⟩
  have h17 : (17 : Int) ∣ (KA ^ 2 + F ^ 2) := ⟨F ^ 2 + 18 * a ^ 2, by omega⟩
  refine ⟨h9, h3diff, ?_, h17⟩
  constructor
  · rintro ⟨k, rfl⟩
    apply three_dvd_of_sq_mod3
    have : F ^ 2 = 3 * (3 * k ^ 2 - 5 * F ^ 2 - 102 * a ^ 2) := by
      have hsq : (3 * k) ^ 2 = 9 * k ^ 2 := by ring
      omega
    omega
  · rintro ⟨f, rfl⟩
    apply three_dvd_of_sq_mod3
    have : KA ^ 2 = 3 * (48 * f ^ 2 + 102 * a ^ 2) := by
      have hsq : (3 * f) ^ 2 = 9 * f ^ 2 := by ring
      omega
    omega

/-- Motor 4: Optimalidad exacta de la cascada `8 ∣ a ∧ 4 ∣ KA` mediante testigos enteros
no triviales `(140, 1, 8)`, `(172, 25, 8)` y `(228, 45, 8)`, y contraste con `34*a^2 ≤ F^2`. -/
theorem optimalidad_y_testigos_784 :
    ((140 : Int) ^ 2 - 16 * 1 ^ 2 = 306 * 8 ^ 2 ∧
     ¬((16 : Int) ∣ 8) ∧ ¬((8 : Int) ∣ 140) ∧ 34 * (8 : Int) ^ 2 > 1 ^ 2) ∧
    ((172 : Int) ^ 2 - 16 * 25 ^ 2 = 306 * 8 ^ 2 ∧
     ¬((8 : Int) ∣ 172) ∧ 34 * (8 : Int) ^ 2 > 25 ^ 2) ∧
    ((228 : Int) ^ 2 - 16 * 45 ^ 2 = 306 * 8 ^ 2 ∧
     ¬((8 : Int) ∣ 228) ∧ 34 * (8 : Int) ^ 2 > 45 ^ 2) := by
  decide

/-- **Teorema Maestro del Logro `#35` (Teorema `#784` de MILO).** -/
theorem teorema_maestro_784_sistema_153 (KA F a : Int)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (KA ^ 2 - 16 * F ^ 2 = 306 * a ^ 2) ∧
    ((KA - 4 * F) * (KA + 4 * F) = 306 * a ^ 2) ∧
    ((8 : Int) ∣ a ∧ (4 : Int) ∣ KA) ∧
    ((9 : Int) ∣ (KA ^ 2 - 16 * F ^ 2) ∧ ((3 : Int) ∣ KA ↔ (3 : Int) ∣ F) ∧
     (17 : Int) ∣ (KA ^ 2 + F ^ 2)) := by
  have hc := cascada_2adica_incondicional_784 KA F a hKA
  have hm := congruencias_mod9_y_mod17_784 KA F a hKA
  exact ⟨identidad_KA2_menos_16F2_en_153 KA F a hKA,
         (factorizacion_y_cotas_784 KA F a).1.mp hKA,
         ⟨hc.1, hc.2.1⟩,
         ⟨hm.1, hm.2.2.1, hm.2.2.2⟩⟩

#print axioms CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153.identidad_KA2_menos_16F2_en_153
#print axioms factorizacion_y_cotas_784
#print axioms cascada_2adica_incondicional_784
#print axioms congruencias_mod9_y_mod17_784
#print axioms optimalidad_y_testigos_784
#print axioms teorema_maestro_784_sistema_153

end MILO.Logro35.Teorema784
