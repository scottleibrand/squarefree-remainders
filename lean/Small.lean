import Basic
namespace Sieve.Small
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem b0 : batch 0 128 (List.range' 1 14) = true := by decide +kernel
theorem b1 : batch 128 128 (List.range' 1 14) = true := by decide +kernel
theorem b2 : batch 256 128 (List.range' 1 14) = true := by decide +kernel
theorem b3 : batch 384 128 (List.range' 1 14) = true := by decide +kernel
theorem b4 : batch 512 128 (List.range' 1 14) = true := by decide +kernel
theorem b5 : batch 640 128 (List.range' 1 14) = true := by decide +kernel
theorem b6 : batch 768 128 (List.range' 1 14) = true := by decide +kernel
theorem b7 : batch 896 128 (List.range' 1 14) = true := by decide +kernel
theorem b8 : batch 1024 128 (List.range' 1 14) = true := by decide +kernel
theorem b9 : batch 1152 128 (List.range' 1 14) = true := by decide +kernel
theorem b10 : batch 1280 128 (List.range' 1 14) = true := by decide +kernel
theorem b11 : batch 1408 128 (List.range' 1 14) = true := by decide +kernel
theorem b12 : batch 1536 128 (List.range' 1 14) = true := by decide +kernel
theorem b13 : batch 1664 128 (List.range' 1 14) = true := by decide +kernel
theorem b14 : batch 1792 128 (List.range' 1 14) = true := by decide +kernel
theorem b15 : batch 1920 128 (List.range' 1 14) = true := by decide +kernel
theorem b16 : batch 2048 128 (List.range' 1 14) = true := by decide +kernel
theorem b17 : batch 2176 128 (List.range' 1 14) = true := by decide +kernel
theorem b18 : batch 2304 128 (List.range' 1 14) = true := by decide +kernel
theorem b19 : batch 2432 128 (List.range' 1 14) = true := by decide +kernel
theorem b20 : batch 2560 128 (List.range' 1 14) = true := by decide +kernel
theorem b21 : batch 2688 128 (List.range' 1 14) = true := by decide +kernel
theorem b22 : batch 2816 128 (List.range' 1 14) = true := by decide +kernel
theorem b23 : batch 2944 128 (List.range' 1 14) = true := by decide +kernel
theorem b24 : batch 3072 128 (List.range' 1 14) = true := by decide +kernel
theorem b25 : batch 3200 128 (List.range' 1 14) = true := by decide +kernel
theorem b26 : batch 3328 128 (List.range' 1 14) = true := by decide +kernel
theorem b27 : batch 3456 128 (List.range' 1 14) = true := by decide +kernel
theorem b28 : batch 3584 128 (List.range' 1 14) = true := by decide +kernel
theorem b29 : batch 3712 128 (List.range' 1 14) = true := by decide +kernel
theorem b30 : batch 3840 128 (List.range' 1 14) = true := by decide +kernel
theorem b31 : batch 3968 128 (List.range' 1 14) = true := by decide +kernel
theorem b32 : batch 4096 128 (List.range' 1 14) = true := by decide +kernel
theorem b33 : batch 4224 128 (List.range' 1 14) = true := by decide +kernel
theorem b34 : batch 4352 128 (List.range' 1 14) = true := by decide +kernel
theorem b35 : batch 4480 128 (List.range' 1 14) = true := by decide +kernel
theorem b36 : batch 4608 128 (List.range' 1 14) = true := by decide +kernel
theorem b37 : batch 4736 128 (List.range' 1 14) = true := by decide +kernel
theorem b38 : batch 4864 128 (List.range' 1 14) = true := by decide +kernel
theorem b39 : batch 4992 128 (List.range' 1 14) = true := by decide +kernel
theorem b40 : batch 5120 128 (List.range' 1 14) = true := by decide +kernel
theorem b41 : batch 5248 128 (List.range' 1 14) = true := by decide +kernel
theorem b42 : batch 5376 128 (List.range' 1 14) = true := by decide +kernel
theorem b43 : batch 5504 128 (List.range' 1 14) = true := by decide +kernel
theorem b44 : batch 5632 128 (List.range' 1 14) = true := by decide +kernel
theorem b45 : batch 5760 128 (List.range' 1 14) = true := by decide +kernel
theorem b46 : batch 5888 128 (List.range' 1 14) = true := by decide +kernel
theorem b47 : batch 6016 128 (List.range' 1 14) = true := by decide +kernel
theorem b48 : batch 6144 128 (List.range' 1 14) = true := by decide +kernel
theorem b49 : batch 6272 128 (List.range' 1 14) = true := by decide +kernel
theorem b50 : batch 6400 128 (List.range' 1 14) = true := by decide +kernel
theorem b51 : batch 6528 128 (List.range' 1 14) = true := by decide +kernel
theorem b52 : batch 6656 128 (List.range' 1 14) = true := by decide +kernel
theorem b53 : batch 6784 128 (List.range' 1 14) = true := by decide +kernel
theorem b54 : batch 6912 128 (List.range' 1 14) = true := by decide +kernel
theorem b55 : batch 7040 128 (List.range' 1 14) = true := by decide +kernel
theorem b56 : batch 7168 128 (List.range' 1 14) = true := by decide +kernel
theorem b57 : batch 7296 128 (List.range' 1 14) = true := by decide +kernel
theorem b58 : batch 7424 128 (List.range' 1 14) = true := by decide +kernel
theorem b59 : batch 7552 128 (List.range' 1 14) = true := by decide +kernel
theorem b60 : batch 7680 128 (List.range' 1 14) = true := by decide +kernel
theorem b61 : batch 7808 128 (List.range' 1 14) = true := by decide +kernel
theorem b62 : batch 7936 128 (List.range' 1 14) = true := by decide +kernel
theorem b63 : batch 8064 127 (List.range' 1 14) = true := by decide +kernel
theorem small14 {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1) (hu : n ≤ 16384) : Certify.Good 14 n := by
  let i := (n-3)/2
  have lt : i < 8191 := by unfold i; omega
  have e : n = 2*i+3 := by unfold i; omega
  rw [e]
  by_cases h32 : i < 4096
  ·
    by_cases h16 : i < 2048
    ·
      by_cases h8 : i < 1024
      ·
        by_cases h4 : i < 512
        ·
          by_cases h2 : i < 256
          ·
            by_cases h1 : i < 128
            ·
              exact within _ _ b0 i (by omega) (by omega)
            ·
              exact within _ _ b1 i (by omega) (by omega)
          ·
            by_cases h3 : i < 384
            ·
              exact within _ _ b2 i (by omega) (by omega)
            ·
              exact within _ _ b3 i (by omega) (by omega)
        ·
          by_cases h6 : i < 768
          ·
            by_cases h5 : i < 640
            ·
              exact within _ _ b4 i (by omega) (by omega)
            ·
              exact within _ _ b5 i (by omega) (by omega)
          ·
            by_cases h7 : i < 896
            ·
              exact within _ _ b6 i (by omega) (by omega)
            ·
              exact within _ _ b7 i (by omega) (by omega)
      ·
        by_cases h12 : i < 1536
        ·
          by_cases h10 : i < 1280
          ·
            by_cases h9 : i < 1152
            ·
              exact within _ _ b8 i (by omega) (by omega)
            ·
              exact within _ _ b9 i (by omega) (by omega)
          ·
            by_cases h11 : i < 1408
            ·
              exact within _ _ b10 i (by omega) (by omega)
            ·
              exact within _ _ b11 i (by omega) (by omega)
        ·
          by_cases h14 : i < 1792
          ·
            by_cases h13 : i < 1664
            ·
              exact within _ _ b12 i (by omega) (by omega)
            ·
              exact within _ _ b13 i (by omega) (by omega)
          ·
            by_cases h15 : i < 1920
            ·
              exact within _ _ b14 i (by omega) (by omega)
            ·
              exact within _ _ b15 i (by omega) (by omega)
    ·
      by_cases h24 : i < 3072
      ·
        by_cases h20 : i < 2560
        ·
          by_cases h18 : i < 2304
          ·
            by_cases h17 : i < 2176
            ·
              exact within _ _ b16 i (by omega) (by omega)
            ·
              exact within _ _ b17 i (by omega) (by omega)
          ·
            by_cases h19 : i < 2432
            ·
              exact within _ _ b18 i (by omega) (by omega)
            ·
              exact within _ _ b19 i (by omega) (by omega)
        ·
          by_cases h22 : i < 2816
          ·
            by_cases h21 : i < 2688
            ·
              exact within _ _ b20 i (by omega) (by omega)
            ·
              exact within _ _ b21 i (by omega) (by omega)
          ·
            by_cases h23 : i < 2944
            ·
              exact within _ _ b22 i (by omega) (by omega)
            ·
              exact within _ _ b23 i (by omega) (by omega)
      ·
        by_cases h28 : i < 3584
        ·
          by_cases h26 : i < 3328
          ·
            by_cases h25 : i < 3200
            ·
              exact within _ _ b24 i (by omega) (by omega)
            ·
              exact within _ _ b25 i (by omega) (by omega)
          ·
            by_cases h27 : i < 3456
            ·
              exact within _ _ b26 i (by omega) (by omega)
            ·
              exact within _ _ b27 i (by omega) (by omega)
        ·
          by_cases h30 : i < 3840
          ·
            by_cases h29 : i < 3712
            ·
              exact within _ _ b28 i (by omega) (by omega)
            ·
              exact within _ _ b29 i (by omega) (by omega)
          ·
            by_cases h31 : i < 3968
            ·
              exact within _ _ b30 i (by omega) (by omega)
            ·
              exact within _ _ b31 i (by omega) (by omega)
  ·
    by_cases h48 : i < 6144
    ·
      by_cases h40 : i < 5120
      ·
        by_cases h36 : i < 4608
        ·
          by_cases h34 : i < 4352
          ·
            by_cases h33 : i < 4224
            ·
              exact within _ _ b32 i (by omega) (by omega)
            ·
              exact within _ _ b33 i (by omega) (by omega)
          ·
            by_cases h35 : i < 4480
            ·
              exact within _ _ b34 i (by omega) (by omega)
            ·
              exact within _ _ b35 i (by omega) (by omega)
        ·
          by_cases h38 : i < 4864
          ·
            by_cases h37 : i < 4736
            ·
              exact within _ _ b36 i (by omega) (by omega)
            ·
              exact within _ _ b37 i (by omega) (by omega)
          ·
            by_cases h39 : i < 4992
            ·
              exact within _ _ b38 i (by omega) (by omega)
            ·
              exact within _ _ b39 i (by omega) (by omega)
      ·
        by_cases h44 : i < 5632
        ·
          by_cases h42 : i < 5376
          ·
            by_cases h41 : i < 5248
            ·
              exact within _ _ b40 i (by omega) (by omega)
            ·
              exact within _ _ b41 i (by omega) (by omega)
          ·
            by_cases h43 : i < 5504
            ·
              exact within _ _ b42 i (by omega) (by omega)
            ·
              exact within _ _ b43 i (by omega) (by omega)
        ·
          by_cases h46 : i < 5888
          ·
            by_cases h45 : i < 5760
            ·
              exact within _ _ b44 i (by omega) (by omega)
            ·
              exact within _ _ b45 i (by omega) (by omega)
          ·
            by_cases h47 : i < 6016
            ·
              exact within _ _ b46 i (by omega) (by omega)
            ·
              exact within _ _ b47 i (by omega) (by omega)
    ·
      by_cases h56 : i < 7168
      ·
        by_cases h52 : i < 6656
        ·
          by_cases h50 : i < 6400
          ·
            by_cases h49 : i < 6272
            ·
              exact within _ _ b48 i (by omega) (by omega)
            ·
              exact within _ _ b49 i (by omega) (by omega)
          ·
            by_cases h51 : i < 6528
            ·
              exact within _ _ b50 i (by omega) (by omega)
            ·
              exact within _ _ b51 i (by omega) (by omega)
        ·
          by_cases h54 : i < 6912
          ·
            by_cases h53 : i < 6784
            ·
              exact within _ _ b52 i (by omega) (by omega)
            ·
              exact within _ _ b53 i (by omega) (by omega)
          ·
            by_cases h55 : i < 7040
            ·
              exact within _ _ b54 i (by omega) (by omega)
            ·
              exact within _ _ b55 i (by omega) (by omega)
      ·
        by_cases h60 : i < 7680
        ·
          by_cases h58 : i < 7424
          ·
            by_cases h57 : i < 7296
            ·
              exact within _ _ b56 i (by omega) (by omega)
            ·
              exact within _ _ b57 i (by omega) (by omega)
          ·
            by_cases h59 : i < 7552
            ·
              exact within _ _ b58 i (by omega) (by omega)
            ·
              exact within _ _ b59 i (by omega) (by omega)
        ·
          by_cases h62 : i < 7936
          ·
            by_cases h61 : i < 7808
            ·
              exact within _ _ b60 i (by omega) (by omega)
            ·
              exact within _ _ b61 i (by omega) (by omega)
          ·
            by_cases h63 : i < 8064
            ·
              exact within _ _ b62 i (by omega) (by omega)
            ·
              exact within _ _ b63 i (by omega) (by omega)
end Sieve.Small
#print axioms Sieve.Small.small14
