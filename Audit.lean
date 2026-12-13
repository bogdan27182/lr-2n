module

import HeightTwo

open HeightTwo

-- The height-two theorem, stability, and cell identification
#print axioms height_two
#print axioms height_two_stability
#print axioms cellIdentification

-- Assembly and replacement
#print axioms main_of_extraction
#print axioms stability_of_extraction
#print axioms main_of_stability
#print axioms replacement

-- Section 2
#print axioms strictMeasure_le_rows
#print axioms strictMeasure_ge_of_centres

-- Proposition 3.1 and Lemma 4.1 (finitary; inputs to `ProfileExtraction`)
#print axioms low_doubles
#print axioms rare
#print axioms prop31
#print axioms empty_sites
#print axioms reflection_L1

-- Section 7
#print axioms pair_count
#print axioms model_U0
#print axioms model_step
#print axioms model_double
#print axioms mass_of_sym
#print axioms profile_classification
#print axioms model_classification

-- Theorem 1.2 assembly
#print axioms pad_low

-- Cell densities and profile extraction
#print axioms cell_limits_all
#print axioms cell_limit_add
#print axioms cell_limit_le
#print axioms sdiff_model_of_cells
#print axioms extraction_of_cells
#print axioms main_of_identification
#print axioms cell_limit_total
#print axioms cell_limit_refine

-- Exponential sums
#print axioms norm_sum_eC_le
#print axioms integral_eC_int
#print axioms convolution_identity
#print axioms parseval
#print axioms parseval_norm
#print axioms pair_sum_perturb

-- Lemma 5.1 (finitary, uniform in V)
#print axioms progression_sum_le
#print axioms rough_sum_le
#print axioms arc_count
#print axioms twisted_reflection
#print axioms bad_point
#print axioms divergent_small
#print axioms totient_sq_ge
#print axioms card_rough_class_le
#print axioms one_bad_class
#print axioms rational_small

-- Lemmas 5.2 and 5.3 (finitary, uniform in V)
#print axioms dvd_Mabs
#print axioms fourier_close
#print axioms sum_boxAvg_eC
#print axioms pair_replace
#print axioms interval_close
#print axioms pair_replace_compl

-- From physical box averages and free denominators to reflected cutoff profiles
#print axioms exists_cellCDFLimit
#print axioms physical_free_periods
#print axioms physical_period_cell_inequality
#print axioms box_purity
#print axioms boxAvg_re_tendsto
#print axioms cell_no_mixed
#print axioms identify_cutoff
