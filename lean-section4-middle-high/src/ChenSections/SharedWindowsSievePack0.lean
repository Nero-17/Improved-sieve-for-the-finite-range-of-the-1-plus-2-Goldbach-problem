import ChenSections.SharedWindowsSieveCore

/-! Packed proper divisors for disjoint integer intervals. Every omitted integer
has its divisor verified by the Lean kernel. -/
namespace ChenSections.WindowSieve

set_option maxRecDepth 4000
set_option maxHeartbeats 0

private theorem block_56_58 : mass 56 58 ≤ 0 :=
  certify 1 56 0xc02 0 (by decide +kernel)

private theorem block_58_59 : mass 58 59 ≤ 0 :=
  certify 0 58 0x2 0 (by decide +kernel)

theorem cell_56_59 : mass 56 59 ≤ 0 :=
  append (by decide) (by decide) block_56_58 block_58_59

private theorem block_59_61 : mass 59 61 ≤ 16949152543 :=
  certify 1 59 0x800 16949152543 (by decide +kernel)

theorem cell_59_61 : mass 59 61 ≤ 16949152543 := block_59_61

private theorem block_61_63 : mass 61 63 ≤ 16393442623 :=
  certify 1 61 0x800 16393442623 (by decide +kernel)

theorem cell_61_63 : mass 61 63 ≤ 16393442623 := block_61_63

private theorem block_63_65 : mass 63 65 ≤ 0 :=
  certify 1 63 0x803 0 (by decide +kernel)

theorem cell_63_65 : mass 63 65 ≤ 0 := block_63_65

private theorem block_65_67 : mass 65 67 ≤ 0 :=
  certify 1 65 0x805 0 (by decide +kernel)

theorem cell_65_67 : mass 65 67 ≤ 0 := block_65_67

private theorem block_67_69 : mass 67 69 ≤ 14925373135 :=
  certify 1 67 0x800 14925373135 (by decide +kernel)

theorem cell_67_69 : mass 67 69 ≤ 14925373135 := block_67_69

private theorem block_69_71 : mass 69 71 ≤ 0 :=
  certify 1 69 0x803 0 (by decide +kernel)

private theorem block_71_72 : mass 71 72 ≤ 14084507043 :=
  certify 0 71 0x0 14084507043 (by decide +kernel)

theorem cell_69_72 : mass 69 72 ≤ 14084507043 :=
  append (by decide) (by decide) block_69_71 block_71_72

private theorem block_72_74 : mass 72 74 ≤ 13698630137 :=
  certify 1 72 0x2 13698630137 (by decide +kernel)

theorem cell_72_74 : mass 72 74 ≤ 13698630137 := block_72_74

private theorem block_74_76 : mass 74 76 ≤ 0 :=
  certify 1 74 0xc02 0 (by decide +kernel)

theorem cell_74_76 : mass 74 76 ≤ 0 := block_74_76

private theorem block_76_78 : mass 76 78 ≤ 0 :=
  certify 1 76 0x1c02 0 (by decide +kernel)

private theorem block_78_79 : mass 78 79 ≤ 0 :=
  certify 0 78 0x2 0 (by decide +kernel)

theorem cell_76_79 : mass 76 79 ≤ 0 :=
  append (by decide) (by decide) block_76_78 block_78_79

private theorem block_79_81 : mass 79 81 ≤ 12658227849 :=
  certify 1 79 0x800 12658227849 (by decide +kernel)

theorem cell_79_81 : mass 79 81 ≤ 12658227849 := block_79_81

private theorem block_81_83 : mass 81 83 ≤ 0 :=
  certify 1 81 0x803 0 (by decide +kernel)

private theorem block_83_84 : mass 83 84 ≤ 12048192772 :=
  certify 0 83 0x0 12048192772 (by decide +kernel)

theorem cell_81_84 : mass 81 84 ≤ 12048192772 :=
  append (by decide) (by decide) block_81_83 block_83_84

private theorem block_84_86 : mass 84 86 ≤ 0 :=
  certify 1 84 0x1402 0 (by decide +kernel)

theorem cell_84_86 : mass 84 86 ≤ 0 := block_84_86

private theorem block_86_88 : mass 86 88 ≤ 0 :=
  certify 1 86 0xc02 0 (by decide +kernel)

private theorem block_88_89 : mass 88 89 ≤ 0 :=
  certify 0 88 0x2 0 (by decide +kernel)

theorem cell_86_89 : mass 86 89 ≤ 0 :=
  append (by decide) (by decide) block_86_88 block_88_89

private theorem block_89_91 : mass 89 91 ≤ 11235955057 :=
  certify 1 89 0x800 11235955057 (by decide +kernel)

private theorem block_91_92 : mass 91 92 ≤ 0 :=
  certify 0 91 0x7 0 (by decide +kernel)

theorem cell_89_92 : mass 89 92 ≤ 11235955057 :=
  append (by decide) (by decide) block_89_91 block_91_92

private theorem block_92_94 : mass 92 94 ≤ 0 :=
  certify 1 92 0xc02 0 (by decide +kernel)

private theorem block_94_95 : mass 94 95 ≤ 0 :=
  certify 0 94 0x2 0 (by decide +kernel)

theorem cell_92_95 : mass 92 95 ≤ 0 :=
  append (by decide) (by decide) block_92_94 block_94_95

private theorem block_95_97 : mass 95 97 ≤ 0 :=
  certify 1 95 0x805 0 (by decide +kernel)

private theorem block_97_98 : mass 97 98 ≤ 10309278351 :=
  certify 0 97 0x0 10309278351 (by decide +kernel)

theorem cell_95_98 : mass 95 98 ≤ 10309278351 :=
  append (by decide) (by decide) block_95_97 block_97_98

private theorem block_98_100 : mass 98 100 ≤ 0 :=
  certify 1 98 0xc02 0 (by decide +kernel)

private theorem block_100_101 : mass 100 101 ≤ 0 :=
  certify 0 100 0x2 0 (by decide +kernel)

theorem cell_98_101 : mass 98 101 ≤ 0 :=
  append (by decide) (by decide) block_98_100 block_100_101

private theorem block_101_103 : mass 101 103 ≤ 9900990100 :=
  certify 1 101 0x800 9900990100 (by decide +kernel)

private theorem block_103_104 : mass 103 104 ≤ 9708737865 :=
  certify 0 103 0x0 9708737865 (by decide +kernel)

theorem cell_101_104 : mass 101 104 ≤ 19609727965 :=
  append (by decide) (by decide) block_101_103 block_103_104

private theorem block_104_106 : mass 104 106 ≤ 0 :=
  certify 1 104 0xc02 0 (by decide +kernel)

private theorem block_106_107 : mass 106 107 ≤ 0 :=
  certify 0 106 0x2 0 (by decide +kernel)

theorem cell_104_107 : mass 104 107 ≤ 0 :=
  append (by decide) (by decide) block_104_106 block_106_107

private theorem block_107_111 : mass 107 111 ≤ 18520106320 :=
  certify 2 107 0x80000800 18520106320 (by decide +kernel)

theorem cell_107_111 : mass 107 111 ≤ 18520106320 := block_107_111

private theorem block_111_113 : mass 111 113 ≤ 0 :=
  certify 1 111 0x803 0 (by decide +kernel)

private theorem block_113_114 : mass 113 114 ≤ 8849557523 :=
  certify 0 113 0x0 8849557523 (by decide +kernel)

theorem cell_111_114 : mass 111 114 ≤ 8849557523 :=
  append (by decide) (by decide) block_111_113 block_113_114

private theorem block_114_118 : mass 114 118 ≤ 0 :=
  certify 2 114 0xc0201402 0 (by decide +kernel)

theorem cell_114_118 : mass 114 118 ≤ 0 := block_114_118

private theorem block_118_122 : mass 118 122 ≤ 0 :=
  certify 2 118 0x2c0201c02 0 (by decide +kernel)

theorem cell_118_122 : mass 118 122 ≤ 0 := block_118_122

private theorem block_122_126 : mass 122 126 ≤ 0 :=
  certify 2 122 0x140200c02 0 (by decide +kernel)

theorem cell_122_126 : mass 122 126 ≤ 0 := block_122_126

private theorem block_126_128 : mass 126 128 ≤ 7874015749 :=
  certify 1 126 0x2 7874015749 (by decide +kernel)

private theorem block_128_129 : mass 128 129 ≤ 0 :=
  certify 0 128 0x2 0 (by decide +kernel)

theorem cell_126_129 : mass 126 129 ≤ 7874015749 :=
  append (by decide) (by decide) block_126_128 block_128_129

private theorem block_129_133 : mass 129 133 ≤ 7633587787 :=
  certify 2 129 0x80000803 7633587787 (by decide +kernel)

private theorem block_133_134 : mass 133 134 ≤ 0 :=
  certify 0 133 0x7 0 (by decide +kernel)

theorem cell_129_134 : mass 129 134 ≤ 7633587787 :=
  append (by decide) (by decide) block_129_133 block_133_134

private theorem block_134_138 : mass 134 138 ≤ 7299270073 :=
  certify 2 134 0x200c02 7299270073 (by decide +kernel)

theorem cell_134_138 : mass 134 138 ≤ 7299270073 := block_134_138

private theorem block_138_142 : mass 138 142 ≤ 7194244605 :=
  certify 2 138 0xc0200002 7194244605 (by decide +kernel)

theorem cell_138_142 : mass 138 142 ≤ 7194244605 := block_138_142

private theorem block_142_146 : mass 142 146 ≤ 0 :=
  certify 2 142 0x140202c02 0 (by decide +kernel)

private theorem block_146_147 : mass 146 147 ≤ 0 :=
  certify 0 146 0x2 0 (by decide +kernel)

theorem cell_142_147 : mass 142 147 ≤ 0 :=
  append (by decide) (by decide) block_142_146 block_146_147

private theorem block_147_151 : mass 147 151 ≤ 6711409396 :=
  certify 2 147 0x80000803 6711409396 (by decide +kernel)

theorem cell_147_151 : mass 147 151 ≤ 6711409396 := block_147_151

private theorem block_151_155 : mass 151 155 ≤ 6622516557 :=
  certify 2 151 0x80300800 6622516557 (by decide +kernel)

private theorem block_155_156 : mass 155 156 ≤ 0 :=
  certify 0 155 0x5 0 (by decide +kernel)

theorem cell_151_156 : mass 151 156 ≤ 6622516557 :=
  append (by decide) (by decide) block_151_155 block_155_156

private theorem block_156_160 : mass 156 160 ≤ 6369426752 :=
  certify 2 156 0xc0200002 6369426752 (by decide +kernel)

private theorem block_160_161 : mass 160 161 ≤ 0 :=
  certify 0 160 0x2 0 (by decide +kernel)

theorem cell_156_161 : mass 156 161 ≤ 6369426752 :=
  append (by decide) (by decide) block_156_160 block_160_161

private theorem block_161_165 : mass 161 165 ≤ 6134969326 :=
  certify 2 161 0x80000807 6134969326 (by decide +kernel)

private theorem block_165_166 : mass 165 166 ≤ 0 :=
  certify 0 165 0x3 0 (by decide +kernel)

theorem cell_161_166 : mass 161 166 ≤ 6134969326 :=
  append (by decide) (by decide) block_161_165 block_165_166

private theorem block_166_170 : mass 166 170 ≤ 5988023953 :=
  certify 2 166 0x340200002 5988023953 (by decide +kernel)

private theorem block_170_171 : mass 170 171 ≤ 0 :=
  certify 0 170 0x2 0 (by decide +kernel)

theorem cell_166_171 : mass 166 171 ≤ 5988023953 :=
  append (by decide) (by decide) block_166_170 block_170_171

private theorem block_171_175 : mass 171 175 ≤ 5780346821 :=
  certify 2 171 0x80000803 5780346821 (by decide +kernel)

private theorem block_175_177 : mass 175 177 ≤ 0 :=
  certify 1 175 0x805 0 (by decide +kernel)

theorem cell_171_177 : mass 171 177 ≤ 5780346821 :=
  append (by decide) (by decide) block_171_175 block_175_177

private theorem block_177_181 : mass 177 181 ≤ 5586592179 :=
  certify 2 177 0x80000803 5586592179 (by decide +kernel)

private theorem block_181_182 : mass 181 182 ≤ 5524861879 :=
  certify 0 181 0x0 5524861879 (by decide +kernel)

theorem cell_177_182 : mass 177 182 ≤ 11111454058 :=
  append (by decide) (by decide) block_177_181 block_181_182

private theorem block_182_186 : mass 182 186 ≤ 0 :=
  certify 2 182 0x140200c02 0 (by decide +kernel)

private theorem block_186_188 : mass 186 188 ≤ 0 :=
  certify 1 186 0x2c02 0 (by decide +kernel)

theorem cell_182_188 : mass 182 188 ≤ 0 :=
  append (by decide) (by decide) block_182_186 block_186_188

private theorem block_188_192 : mass 188 192 ≤ 5235602095 :=
  certify 2 188 0x200c02 5235602095 (by decide +kernel)

private theorem block_192_194 : mass 192 194 ≤ 5181347151 :=
  certify 1 192 0x2 5181347151 (by decide +kernel)

theorem cell_188_194 : mass 188 194 ≤ 10416949246 :=
  append (by decide) (by decide) block_188_192 block_192_194

private theorem block_194_198 : mass 194 198 ≤ 5076142132 :=
  certify 2 194 0x200c02 5076142132 (by decide +kernel)

private theorem block_198_200 : mass 198 200 ≤ 5025125629 :=
  certify 1 198 0x2 5025125629 (by decide +kernel)

theorem cell_194_200 : mass 194 200 ≤ 10101267761 :=
  append (by decide) (by decide) block_194_198 block_198_200

private theorem block_200_204 : mass 200 204 ≤ 0 :=
  certify 2 200 0x1c0200c02 0 (by decide +kernel)

private theorem block_204_206 : mass 204 206 ≤ 0 :=
  certify 1 204 0x1402 0 (by decide +kernel)

private theorem block_206_207 : mass 206 207 ≤ 0 :=
  certify 0 206 0x2 0 (by decide +kernel)

private theorem bound_204_207 : mass 204 207 ≤ 0 :=
  append (by decide) (by decide) block_204_206 block_206_207

theorem cell_200_207 : mass 200 207 ≤ 0 :=
  append (by decide) (by decide) block_200_204 bound_204_207

private theorem block_207_211 : mass 207 211 ≤ 0 :=
  certify 2 207 0x80b00803 0 (by decide +kernel)

private theorem block_211_213 : mass 211 213 ≤ 4739336493 :=
  certify 1 211 0x800 4739336493 (by decide +kernel)

theorem cell_207_213 : mass 207 213 ≤ 4739336493 :=
  append (by decide) (by decide) block_207_211 block_211_213

private theorem block_213_217 : mass 213 217 ≤ 0 :=
  certify 2 213 0x80500803 0 (by decide +kernel)

private theorem block_217_219 : mass 217 219 ≤ 0 :=
  certify 1 217 0x807 0 (by decide +kernel)

private theorem block_219_220 : mass 219 220 ≤ 0 :=
  certify 0 219 0x3 0 (by decide +kernel)

private theorem bound_217_220 : mass 217 220 ≤ 0 :=
  append (by decide) (by decide) block_217_219 block_219_220

theorem cell_213_220 : mass 213 220 ≤ 0 :=
  append (by decide) (by decide) block_213_217 bound_217_220

private theorem block_220_224 : mass 220 224 ≤ 4484304933 :=
  certify 2 220 0x203402 4484304933 (by decide +kernel)

private theorem block_224_226 : mass 224 226 ≤ 0 :=
  certify 1 224 0xc02 0 (by decide +kernel)

private theorem block_226_227 : mass 226 227 ≤ 0 :=
  certify 0 226 0x2 0 (by decide +kernel)

private theorem bound_224_227 : mass 224 227 ≤ 0 :=
  append (by decide) (by decide) block_224_226 block_226_227

theorem cell_220_227 : mass 220 227 ≤ 4484304933 :=
  append (by decide) (by decide) block_220_224 bound_224_227

private theorem block_227_231 : mass 227 231 ≤ 8772098572 :=
  certify 2 227 0x80000800 8772098572 (by decide +kernel)

private theorem block_231_233 : mass 231 233 ≤ 0 :=
  certify 1 231 0x803 0 (by decide +kernel)

private theorem block_233_234 : mass 233 234 ≤ 4291845494 :=
  certify 0 233 0x0 4291845494 (by decide +kernel)

private theorem bound_231_234 : mass 231 234 ≤ 4291845494 :=
  append (by decide) (by decide) block_231_233 block_233_234

theorem cell_227_234 : mass 227 234 ≤ 13063944066 :=
  append (by decide) (by decide) block_227_231 bound_231_234

private theorem block_234_242 : mass 234 242 ≤ 8333478013 :=
  certify 3 234 0x20000200c0201402 8333478013 (by decide +kernel)

theorem cell_234_242 : mass 234 242 ≤ 8333478013 := block_234_242

private theorem block_242_246 : mass 242 246 ≤ 0 :=
  certify 2 242 0x140200c02 0 (by decide +kernel)

private theorem block_246_248 : mass 246 248 ≤ 0 :=
  certify 1 246 0x3402 0 (by decide +kernel)

private theorem block_248_249 : mass 248 249 ≤ 0 :=
  certify 0 248 0x2 0 (by decide +kernel)

private theorem bound_246_249 : mass 246 249 ≤ 0 :=
  append (by decide) (by decide) block_246_248 block_248_249

theorem cell_242_249 : mass 242 249 ≤ 0 :=
  append (by decide) (by decide) block_242_246 bound_246_249

private theorem block_249_257 : mass 249 257 ≤ 3984063746 :=
  certify 3 249 0x8030080b0080000803 3984063746 (by decide +kernel)

theorem cell_249_257 : mass 249 257 ≤ 3984063746 := block_249_257

private theorem block_257_265 : mass 257 265 ≤ 7693331953 :=
  certify 3 257 0x800008030080700800 7693331953 (by decide +kernel)

theorem cell_257_265 : mass 257 265 ≤ 7693331953 := block_257_265

private theorem block_265_273 : mass 265 273 ≤ 7407509020 :=
  certify 3 265 0x800008000080300805 7407509020 (by decide +kernel)

private theorem block_273_274 : mass 273 274 ≤ 0 :=
  certify 0 273 0x3 0 (by decide +kernel)

theorem cell_265_274 : mass 265 274 ≤ 7407509020 :=
  append (by decide) (by decide) block_265_273 block_273_274

private theorem block_274_282 : mass 274 282 ≤ 7168827166 :=
  certify 3 274 0x200c020000201402 7168827166 (by decide +kernel)

theorem cell_274_282 : mass 274 282 ≤ 7168827166 := block_274_282

private theorem block_282_290 : mass 282 290 ≤ 3533568905 :=
  certify 3 282 0x440201c0200c0200002 3533568905 (by decide +kernel)

private theorem block_290_291 : mass 290 291 ≤ 0 :=
  certify 0 290 0x2 0 (by decide +kernel)

theorem cell_282_291 : mass 282 291 ≤ 3533568905 :=
  append (by decide) (by decide) block_282_290 block_290_291

private theorem block_291_299 : mass 291 299 ≤ 3412969284 :=
  certify 3 291 0x803008050080000803 3412969284 (by decide +kernel)

private theorem block_299_301 : mass 299 301 ≤ 0 :=
  certify 1 299 0x80d 0 (by decide +kernel)

theorem cell_291_301 : mass 291 301 ≤ 3412969284 :=
  append (by decide) (by decide) block_291_299 block_299_301

private theorem block_301_309 : mass 301 309 ≤ 3257328991 :=
  certify 3 301 0x800008050080300807 3257328991 (by decide +kernel)

private theorem block_309_310 : mass 309 310 ≤ 0 :=
  certify 0 309 0x3 0 (by decide +kernel)

theorem cell_301_310 : mass 301 310 ≤ 3257328991 :=
  append (by decide) (by decide) block_301_309 block_309_310

private theorem block_310_318 : mass 310 318 ≤ 9564896396 :=
  certify 3 310 0x200c020000200002 9564896396 (by decide +kernel)

private theorem block_318_320 : mass 318 320 ≤ 0 :=
  certify 1 318 0x2c02 0 (by decide +kernel)

theorem cell_310_320 : mass 310 320 ≤ 9564896396 :=
  append (by decide) (by decide) block_310_318 block_318_320

private theorem block_320_328 : mass 320 328 ≤ 0 :=
  certify 3 320 0xc02014020440200c02 0 (by decide +kernel)

private theorem block_328_330 : mass 328 330 ≤ 0 :=
  certify 1 328 0x1c02 0 (by decide +kernel)

theorem cell_320_330 : mass 320 330 ≤ 0 :=
  append (by decide) (by decide) block_320_328 block_328_330

private theorem block_330_338 : mass 330 338 ≤ 5988507088 :=
  certify 3 330 0x20140200c0200002 5988507088 (by decide +kernel)

private theorem block_338_340 : mass 338 340 ≤ 0 :=
  certify 1 338 0xc02 0 (by decide +kernel)

private theorem block_340_341 : mass 340 341 ≤ 0 :=
  certify 0 340 0x2 0 (by decide +kernel)

private theorem bound_338_341 : mass 338 341 ≤ 0 :=
  append (by decide) (by decide) block_338_340 block_340_341

theorem cell_330_341 : mass 330 341 ≤ 5988507088 :=
  append (by decide) (by decide) block_330_338 bound_338_341

private theorem block_341_349 : mass 341 349 ≤ 2881844381 :=
  certify 3 341 0x80000803008070080b 2881844381 (by decide +kernel)

private theorem block_349_351 : mass 349 351 ≤ 2865329513 :=
  certify 1 349 0x800 2865329513 (by decide +kernel)

private theorem block_351_352 : mass 351 352 ≤ 0 :=
  certify 0 351 0x3 0 (by decide +kernel)

private theorem bound_349_352 : mass 349 352 ≤ 2865329513 :=
  append (by decide) (by decide) block_349_351 block_351_352

theorem cell_341_352 : mass 341 352 ≤ 5747173894 :=
  append (by decide) (by decide) block_341_349 bound_349_352

private theorem block_352_360 : mass 352 360 ≤ 5618376511 :=
  certify 3 352 0x200c020140200002 5618376511 (by decide +kernel)

private theorem block_360_362 : mass 360 362 ≤ 0 :=
  certify 1 360 0x4c02 0 (by decide +kernel)

private theorem block_362_363 : mass 362 363 ≤ 0 :=
  certify 0 362 0x2 0 (by decide +kernel)

private theorem bound_360_363 : mass 360 363 ≤ 0 :=
  append (by decide) (by decide) block_360_362 block_362_363

theorem cell_352_363 : mass 352 363 ≤ 5618376511 :=
  append (by decide) (by decide) block_352_360 bound_360_363

private theorem block_363_371 : mass 363 371 ≤ 2724795641 :=
  certify 3 363 0x803008000080500803 2724795641 (by decide +kernel)

private theorem block_371_373 : mass 371 373 ≤ 0 :=
  certify 1 371 0x807 0 (by decide +kernel)

private theorem block_373_374 : mass 373 374 ≤ 2680965148 :=
  certify 0 373 0x0 2680965148 (by decide +kernel)

private theorem bound_371_374 : mass 371 374 ≤ 2680965148 :=
  append (by decide) (by decide) block_371_373 block_373_374

theorem cell_363_374 : mass 363 374 ≤ 5405760789 :=
  append (by decide) (by decide) block_363_371 bound_371_374

private theorem block_374_382 : mass 374 382 ≤ 2638522428 :=
  certify 3 374 0xc02000020340200c02 2638522428 (by decide +kernel)

private theorem block_382_386 : mass 382 386 ≤ 2610966058 :=
  certify 2 382 0x140200002 2610966058 (by decide +kernel)

theorem cell_374_386 : mass 374 386 ≤ 5249488486 :=
  append (by decide) (by decide) block_374_382 block_382_386

private theorem block_386_394 : mass 386 394 ≤ 2570694088 :=
  certify 3 386 0xc02044020000200c02 2570694088 (by decide +kernel)

private theorem block_394_398 : mass 394 398 ≤ 2518891688 :=
  certify 2 394 0x201402 2518891688 (by decide +kernel)

theorem cell_386_398 : mass 386 398 ≤ 5089585776 :=
  append (by decide) (by decide) block_386_394 block_394_398

private theorem block_398_406 : mass 398 406 ≤ 2493765587 :=
  certify 3 398 0xc02034020000200c02 2493765587 (by decide +kernel)

private theorem block_406_410 : mass 406 410 ≤ 2444987776 :=
  certify 2 406 0x202c02 2444987776 (by decide +kernel)

private theorem block_410_411 : mass 410 411 ≤ 0 :=
  certify 0 410 0x2 0 (by decide +kernel)

private theorem bound_406_411 : mass 406 411 ≤ 2444987776 :=
  append (by decide) (by decide) block_406_410 block_410_411

theorem cell_398_411 : mass 398 411 ≤ 4938753363 :=
  append (by decide) (by decide) block_398_406 bound_406_411

private theorem block_411_419 : mass 411 419 ≤ 0 :=
  certify 3 411 0x803008050080700803 0 (by decide +kernel)

private theorem block_419_423 : mass 419 423 ≤ 4761931758 :=
  certify 2 419 0x80000800 4761931758 (by decide +kernel)

private theorem block_423_424 : mass 423 424 ≤ 0 :=
  certify 0 423 0x3 0 (by decide +kernel)

private theorem bound_419_424 : mass 419 424 ≤ 4761931758 :=
  append (by decide) (by decide) block_419_423 block_423_424

theorem cell_411_424 : mass 411 424 ≤ 4761931758 :=
  append (by decide) (by decide) block_411_419 bound_419_424

private theorem block_424_432 : mass 424 432 ≤ 2320185615 :=
  certify 3 424 0x200c0201c0201402 2320185615 (by decide +kernel)

private theorem block_432_436 : mass 432 436 ≤ 2309468823 :=
  certify 2 432 0xc0200002 2309468823 (by decide +kernel)

private theorem block_436_437 : mass 436 437 ≤ 0 :=
  certify 0 436 0x2 0 (by decide +kernel)

private theorem bound_432_437 : mass 432 437 ≤ 2309468823 :=
  append (by decide) (by decide) block_432_436 block_436_437

theorem cell_424_437 : mass 424 437 ≤ 4629654438 :=
  append (by decide) (by decide) block_424_432 bound_432_437

private theorem block_437_445 : mass 437 445 ≤ 4535240673 :=
  certify 3 437 0x800008030080000813 4535240673 (by decide +kernel)

private theorem block_445_449 : mass 445 449 ≤ 0 :=
  certify 2 445 0x80300805 0 (by decide +kernel)

private theorem block_449_451 : mass 449 451 ≤ 2227171493 :=
  certify 1 449 0x800 2227171493 (by decide +kernel)

private theorem bound_445_451 : mass 445 451 ≤ 2227171493 :=
  append (by decide) (by decide) block_445_449 block_449_451

theorem cell_437_451 : mass 437 451 ≤ 6762412166 :=
  append (by decide) (by decide) block_437_445 bound_445_451

private theorem block_451_459 : mass 451 459 ≤ 2188183808 :=
  certify 3 451 0x80000805008030080b 2188183808 (by decide +kernel)

private theorem block_459_463 : mass 459 463 ≤ 2169197397 :=
  certify 2 459 0x80000803 2169197397 (by decide +kernel)

private theorem block_463_465 : mass 463 465 ≤ 2159827214 :=
  certify 1 463 0x800 2159827214 (by decide +kernel)

private theorem block_465_466 : mass 465 466 ≤ 0 :=
  certify 0 465 0x3 0 (by decide +kernel)

private theorem bound_451_463 : mass 451 463 ≤ 4357381205 :=
  append (by decide) (by decide) block_451_459 block_459_463

private theorem bound_463_466 : mass 463 466 ≤ 2159827214 :=
  append (by decide) (by decide) block_463_465 block_465_466

theorem cell_451_466 : mass 451 466 ≤ 6517208419 :=
  append (by decide) (by decide) bound_451_463 bound_463_466

private theorem block_466_474 : mass 466 474 ≤ 2141327624 :=
  certify 3 466 0x2c0200c0201c0200002 2141327624 (by decide +kernel)

private theorem block_474_478 : mass 474 478 ≤ 0 :=
  certify 2 474 0xc0201402 0 (by decide +kernel)

private theorem block_478_480 : mass 478 480 ≤ 2087682673 :=
  certify 1 478 0x2 2087682673 (by decide +kernel)

private theorem bound_474_480 : mass 474 480 ≤ 2087682673 :=
  append (by decide) (by decide) block_474_478 block_478_480

theorem cell_466_480 : mass 466 480 ≤ 4229010297 :=
  append (by decide) (by decide) block_466_474 bound_474_480

private theorem block_480_496 : mass 480 496 ≤ 4090047969 :=
  certify 4 480 0xc02044020000200c02000020140200c0203402 4090047969 (by decide +kernel)

theorem cell_480_496 : mass 480 496 ≤ 4090047969 := block_480_496

private theorem block_496_504 : mass 496 504 ≤ 3992079588 :=
  certify 3 496 0x200c020000201c02 3992079588 (by decide +kernel)

private theorem block_504_508 : mass 504 508 ≤ 0 :=
  certify 2 504 0xc0201402 0 (by decide +kernel)

private theorem block_508_510 : mass 508 510 ≤ 1964636543 :=
  certify 1 508 0x2 1964636543 (by decide +kernel)

private theorem block_510_511 : mass 510 511 ≤ 0 :=
  certify 0 510 0x2 0 (by decide +kernel)

private theorem bound_496_508 : mass 496 508 ≤ 3992079588 :=
  append (by decide) (by decide) block_496_504 block_504_508

private theorem bound_508_511 : mass 508 511 ≤ 1964636543 :=
  append (by decide) (by decide) block_508_510 block_510_511

theorem cell_496_511 : mass 496 511 ≤ 5956716131 :=
  append (by decide) (by decide) bound_496_508 bound_508_511

private theorem block_511_527 : mass 511 527 ≤ 3831431687 :=
  certify 4 511 0x8030080000800008030080b008050080300807 3831431687 (by decide +kernel)

private theorem block_527_528 : mass 527 528 ≤ 0 :=
  certify 0 527 0x11 0 (by decide +kernel)

theorem cell_511_528 : mass 511 528 ≤ 3831431687 :=
  append (by decide) (by decide) block_511_527 block_527_528

private theorem block_528_544 : mass 528 544 ≤ 1848428836 :=
  certify 4 528 0xc020000201c0200c02014020340200c0205c02 1848428836 (by decide +kernel)

theorem cell_528_544 : mass 528 544 ≤ 1848428836 := block_528_544

private theorem block_544_560 : mass 544 560 ≤ 3623485702 :=
  certify 4 544 0x34020000200c0201c0204c0200c020000201402 3623485702 (by decide +kernel)

private theorem block_560_562 : mass 560 562 ≤ 0 :=
  certify 1 560 0xc02 0 (by decide +kernel)

theorem cell_544_562 : mass 544 562 ≤ 3623485702 :=
  append (by decide) (by decide) block_544_560 block_560_562

private theorem block_562_578 : mass 562 578 ≤ 7018083920 :=
  certify 4 562 0x20140200c02000020000200c020140200002 7018083920 (by decide +kernel)

private theorem block_578_580 : mass 578 580 ≤ 0 :=
  certify 1 578 0xc02 0 (by decide +kernel)

theorem cell_562_580 : mass 562 580 ≤ 7018083920 :=
  append (by decide) (by decide) block_562_578 block_578_580

private theorem block_580_596 : mass 580 596 ≤ 3389918154 :=
  certify 4 580 0x14020000200c0204c020000200c0202c0201c02 3389918154 (by decide +kernel)

private theorem block_596_598 : mass 596 598 ≤ 0 :=
  certify 1 596 0xc02 0 (by decide +kernel)

theorem cell_580_598 : mass 580 598 ≤ 3389918154 :=
  append (by decide) (by decide) block_580_596 block_596_598

private theorem block_598_614 : mass 598 614 ≤ 6612110422 :=
  certify 4 598 0x20340200c02000020140200c020000200002 6612110422 (by decide +kernel)

private theorem block_614_616 : mass 614 616 ≤ 0 :=
  certify 1 614 0xc02 0 (by decide +kernel)

private theorem block_616_617 : mass 616 617 ≤ 0 :=
  certify 0 616 0x2 0 (by decide +kernel)

private theorem bound_614_617 : mass 614 617 ≤ 0 :=
  append (by decide) (by decide) block_614_616 block_616_617

theorem cell_598_617 : mass 598 617 ≤ 6612110422 :=
  append (by decide) (by decide) block_598_614 bound_614_617

private theorem block_617_633 : mass 617 633 ≤ 4821040483 :=
  certify 4 617 0x80000811008030080500807008030080000800 4821040483 (by decide +kernel)

private theorem block_633_637 : mass 633 637 ≤ 0 :=
  certify 2 633 0x80500803 0 (by decide +kernel)

theorem cell_617_637 : mass 617 637 ≤ 4821040483 :=
  append (by decide) (by decide) block_617_633 block_633_637

private theorem block_637_653 : mass 637 653 ≤ 4660867412 :=
  certify 4 637 0x8030080b008000080300800008000080300807 4660867412 (by decide +kernel)

private theorem block_653_657 : mass 653 657 ≤ 1531393569 :=
  certify 2 653 0x80500800 1531393569 (by decide +kernel)

theorem cell_637_657 : mass 637 657 ≤ 6192260981 :=
  append (by decide) (by decide) block_637_653 block_653_657

private theorem block_657_673 : mass 657 673 ≤ 3030309988 :=
  certify 4 657 0x80b00803008170080500803008000080000803 3030309988 (by decide +kernel)

private theorem block_673_677 : mass 673 677 ≤ 1485884102 :=
  certify 2 673 0x80300800 1485884102 (by decide +kernel)

private theorem block_677_678 : mass 677 678 ≤ 1477104875 :=
  certify 0 677 0x0 1477104875 (by decide +kernel)

private theorem bound_673_678 : mass 673 678 ≤ 2962988977 :=
  append (by decide) (by decide) block_673_677 block_677_678

theorem cell_657_678 : mass 657 678 ≤ 5993298965 :=
  append (by decide) (by decide) block_657_673 bound_673_678

private theorem block_678_694 : mass 678 694 ≤ 2911306847 :=
  certify 4 678 0xc02000020340200c02014020000200c0201c02 2911306847 (by decide +kernel)

private theorem block_694_698 : mass 694 698 ≤ 0 :=
  certify 2 694 0x440201402 0 (by decide +kernel)

private theorem block_698_699 : mass 698 699 ≤ 0 :=
  certify 0 698 0x2 0 (by decide +kernel)

private theorem bound_694_699 : mass 694 699 ≤ 0 :=
  append (by decide) (by decide) block_694_698 block_698_699

theorem cell_678_699 : mass 678 699 ≤ 2911306847 :=
  append (by decide) (by decide) block_678_694 bound_694_699

private theorem block_699_715 : mass 699 715 ≤ 2836970760 :=
  certify 4 699 0x81700803008000080700803008130080000803 2836970760 (by decide +kernel)

private theorem block_715_719 : mass 715 719 ≤ 0 :=
  certify 2 715 0x80300805 0 (by decide +kernel)

private theorem block_719_721 : mass 719 721 ≤ 1390820585 :=
  certify 1 719 0x800 1390820585 (by decide +kernel)

private theorem bound_715_721 : mass 715 721 ≤ 1390820585 :=
  append (by decide) (by decide) block_715_719 block_719_721

theorem cell_699_721 : mass 699 721 ≤ 4227791345 :=
  append (by decide) (by decide) block_699_715 bound_715_721

private theorem block_721_737 : mass 721 737 ≤ 2739772300 :=
  certify 4 721 0x80300800008110080300800008050080300807 2739772300 (by decide +kernel)

private theorem block_737_741 : mass 737 741 ≤ 1353179973 :=
  certify 2 737 0x8000080b 1353179973 (by decide +kernel)

private theorem block_741_743 : mass 741 743 ≤ 0 :=
  certify 1 741 0x803 0 (by decide +kernel)

private theorem block_743_744 : mass 743 744 ≤ 1345895021 :=
  certify 0 743 0x0 1345895021 (by decide +kernel)

private theorem bound_721_741 : mass 721 741 ≤ 4092952273 :=
  append (by decide) (by decide) block_721_737 block_737_741

private theorem bound_741_744 : mass 741 744 ≤ 1345895021 :=
  append (by decide) (by decide) block_741_743 block_743_744

theorem cell_721_744 : mass 721 744 ≤ 5438847294 :=
  append (by decide) (by decide) bound_721_741 bound_741_744

private theorem block_744_760 : mass 744 760 ≤ 2652561887 :=
  certify 4 744 0xc02000020140200c020000201c0200c0201402 2652561887 (by decide +kernel)

private theorem block_760_768 : mass 760 768 ≤ 1314060447 :=
  certify 3 760 0x340200c0201c0200002 1314060447 (by decide +kernel)

theorem cell_744_768 : mass 744 768 ≤ 3966622334 :=
  append (by decide) (by decide) block_744_760 block_760_768

private theorem block_768_784 : mass 768 784 ≤ 2594051179 :=
  certify 4 768 0xc0202c0204c0200c02014020000200c0200002 2594051179 (by decide +kernel)

private theorem block_784_792 : mass 784 792 ≤ 1270648031 :=
  certify 3 784 0x1c0200c020000201402 1270648031 (by decide +kernel)

theorem cell_768_792 : mass 768 792 ≤ 3864699210 :=
  append (by decide) (by decide) block_768_784 block_784_792

private theorem block_792_808 : mass 792 808 ≤ 1254705145 :=
  certify 4 792 0xc020140202c0200c02044020000200c0203402 1254705145 (by decide +kernel)

private theorem block_808_816 : mass 808 816 ≤ 2469139567 :=
  certify 3 808 0x140200c020000200002 2469139567 (by decide +kernel)

private theorem block_816_817 : mass 816 817 ≤ 0 :=
  certify 0 816 0x2 0 (by decide +kernel)

private theorem bound_808_817 : mass 808 817 ≤ 2469139567 :=
  append (by decide) (by decide) block_808_816 block_816_817

theorem cell_792_817 : mass 792 817 ≤ 3723844712 :=
  append (by decide) (by decide) block_792_808 bound_808_817

private theorem block_817_833 : mass 817 833 ≤ 4848556087 :=
  certify 4 817 0x80300800008000080300800008000080300813 4848556087 (by decide +kernel)

private theorem block_833_841 : mass 833 841 ≤ 1191895114 :=
  certify 3 833 0x800008030080500807 1191895114 (by decide +kernel)

private theorem block_841_843 : mass 841 843 ≤ 0 :=
  certify 1 841 0x81d 0 (by decide +kernel)

private theorem bound_833_843 : mass 833 843 ≤ 1191895114 :=
  append (by decide) (by decide) block_833_841 block_841_843

theorem cell_817_843 : mass 817 843 ≤ 6040451201 :=
  append (by decide) (by decide) block_817_833 bound_833_843

private theorem block_843_859 : mass 843 859 ≤ 2339194087 :=
  certify 4 843 0x80000803008000081700803008070080500803 2339194087 (by decide +kernel)

private theorem block_859_867 : mass 859 867 ≤ 2322892906 :=
  certify 3 859 0x805008000080300800 2322892906 (by decide +kernel)

private theorem block_867_869 : mass 867 869 ≤ 0 :=
  certify 1 867 0x803 0 (by decide +kernel)

private theorem block_869_870 : mass 869 870 ≤ 0 :=
  certify 0 869 0xb 0 (by decide +kernel)

private theorem bound_843_867 : mass 843 867 ≤ 4662086993 :=
  append (by decide) (by decide) block_843_859 block_859_867

private theorem bound_867_870 : mass 867 870 ≤ 0 :=
  append (by decide) (by decide) block_867_869 block_869_870

theorem cell_843_870 : mass 843 870 ≤ 4662086993 :=
  append (by decide) (by decide) bound_843_867 bound_867_870

private theorem block_870_886 : mass 870 886 ≤ 3407827468 :=
  certify 4 870 0xc02000020000200c02000020140200c0203402 3407827468 (by decide +kernel)

private theorem block_886_894 : mass 886 894 ≤ 1127395716 :=
  certify 3 886 0x4c0200c0201c0200002 1127395716 (by decide +kernel)

private theorem block_894_898 : mass 894 898 ≤ 0 :=
  certify 2 894 0xc0201402 0 (by decide +kernel)

private theorem bound_886_898 : mass 886 898 ≤ 1127395716 :=
  append (by decide) (by decide) block_886_894 block_894_898

theorem cell_870_898 : mass 870 898 ≤ 4535223184 :=
  append (by decide) (by decide) block_870_886 bound_886_898

private theorem block_898_914 : mass 898 914 ≤ 2200230674 :=
  certify 4 898 0x2c020000200c02000020140200c020440207402 2200230674 (by decide +kernel)

private theorem block_914_922 : mass 914 922 ≤ 1088139282 :=
  certify 3 914 0xc020000201c0200c02 1088139282 (by decide +kernel)

private theorem block_922_926 : mass 922 926 ≤ 0 :=
  certify 2 922 0x140203402 0 (by decide +kernel)

private theorem bound_914_926 : mass 914 926 ≤ 1088139282 :=
  append (by decide) (by decide) block_914_922 block_922_926

theorem cell_898_926 : mass 898 926 ≤ 3288369956 :=
  append (by decide) (by decide) block_898_914 bound_914_926

private theorem block_926_942 : mass 926 942 ≤ 3206361382 :=
  certify 4 926 0x200c02000020140200c0201c020000200c02 3206361382 (by decide +kernel)

private theorem block_942_950 : mass 942 950 ≤ 1055966210 :=
  certify 3 942 0x34020000200c0205c02 1055966210 (by decide +kernel)

private theorem block_950_954 : mass 950 954 ≤ 1049317944 :=
  certify 2 950 0x200c02 1049317944 (by decide +kernel)

private theorem block_954_956 : mass 954 956 ≤ 0 :=
  certify 1 954 0x1402 0 (by decide +kernel)

private theorem bound_926_950 : mass 926 950 ≤ 4262327592 :=
  append (by decide) (by decide) block_926_942 block_942_950

private theorem bound_950_956 : mass 950 956 ≤ 1049317944 :=
  append (by decide) (by decide) block_950_954 block_954_956

theorem cell_926_956 : mass 926 956 ≤ 5311645536 :=
  append (by decide) (by decide) bound_926_950 bound_950_956

private theorem block_956_972 : mass 956 972 ≤ 2063992282 :=
  certify 4 956 0x200c02000020140200c0207c0201c0200c02 2063992282 (by decide +kernel)

private theorem block_972_980 : mass 972 980 ≤ 1023541454 :=
  certify 3 972 0x2c020000200c0201c02 1023541454 (by decide +kernel)

private theorem block_980_984 : mass 980 984 ≤ 1017293998 :=
  certify 2 980 0x200c02 1017293998 (by decide +kernel)

private theorem block_984_986 : mass 984 986 ≤ 0 :=
  certify 1 984 0x1402 0 (by decide +kernel)

private theorem bound_956_980 : mass 956 980 ≤ 3087533736 :=
  append (by decide) (by decide) block_956_972 block_972_980

private theorem bound_980_986 : mass 980 986 ≤ 1017293998 :=
  append (by decide) (by decide) block_980_984 block_984_986

theorem cell_956_986 : mass 956 986 ≤ 4104827734 :=
  append (by decide) (by decide) bound_956_980 bound_980_986

private theorem block_986_1002 : mass 986 1002 ≤ 2012090764 :=
  certify 4 986 0x1c0200c02000020140200c020000205c0200c02 2012090764 (by decide +kernel)

private theorem block_1002_1010 : mass 1002 1010 ≤ 991080278 :=
  certify 3 1002 0x204c0200c0204402 991080278 (by decide +kernel)

private theorem block_1010_1014 : mass 1010 1014 ≤ 987166832 :=
  certify 2 1010 0x200c02 987166832 (by decide +kernel)

private theorem block_1014_1016 : mass 1014 1016 ≤ 0 :=
  certify 1 1014 0x1402 0 (by decide +kernel)

private theorem block_1016_1017 : mass 1016 1017 ≤ 0 :=
  certify 0 1016 0x2 0 (by decide +kernel)

private theorem bound_986_1010 : mass 986 1010 ≤ 3003171042 :=
  append (by decide) (by decide) block_986_1002 block_1002_1010

private theorem bound_1014_1017 : mass 1014 1017 ≤ 0 :=
  append (by decide) (by decide) block_1014_1016 block_1016_1017

private theorem bound_1010_1017 : mass 1010 1017 ≤ 987166832 :=
  append (by decide) (by decide) block_1010_1014 bound_1014_1017

theorem cell_986_1017 : mass 986 1017 ≤ 3990337874 :=
  append (by decide) (by decide) bound_986_1010 bound_1010_1017

private theorem block_1017_1049 : mass 1017 1049 ≤ 4861236424 :=
  certify 5 1017 0x8030080500807008030080000811008030080000800008030080d0080500803008000080000803 4861236424 (by decide +kernel)

private theorem block_1049_1050 : mass 1049 1050 ≤ 953288847 :=
  certify 0 1049 0x0 953288847 (by decide +kernel)

theorem cell_1017_1050 : mass 1017 1050 ≤ 5814525271 :=
  append (by decide) (by decide) block_1017_1049 block_1049_1050

private theorem block_1050_1082 : mass 1050 1082 ≤ 3770169324 :=
  certify 5 1050 0x5c020340200c02014020740200c020000202c0200c02000020000200c0201c020140200c0200002 3770169324 (by decide +kernel)

private theorem block_1082_1083 : mass 1082 1083 ≤ 0 :=
  certify 0 1082 0x2 0 (by decide +kernel)

theorem cell_1050_1083 : mass 1050 1083 ≤ 3770169324 :=
  append (by decide) (by decide) block_1050_1082 block_1082_1083

private theorem block_1083_1115 : mass 1083 1115 ≤ 5471375170 :=
  certify 5 1083 0x8030080b0080000803008050080000803008070080000803008000080000803008000080500803 5471375170 (by decide +kernel)

private theorem block_1115_1117 : mass 1115 1117 ≤ 0 :=
  certify 1 1115 0x805 0 (by decide +kernel)

theorem cell_1083_1117 : mass 1083 1117 ≤ 5471375170 :=
  append (by decide) (by decide) block_1083_1115 block_1115_1117

private theorem block_1117_1149 : mass 1117 1149 ≤ 2671466692 :=
  certify 5 1117 0x81f0080500803008070081100803008050080b0080300800008070080300800008130080300800 2671466692 (by decide +kernel)

private theorem block_1149_1153 : mass 1149 1153 ≤ 868809731 :=
  certify 2 1149 0x80000803 868809731 (by decide +kernel)

theorem cell_1117_1153 : mass 1117 1153 ≤ 3540276423 :=
  append (by decide) (by decide) block_1117_1149 block_1149_1153

private theorem block_1153_1185 : mass 1153 1185 ≤ 3427858933 :=
  certify 5 1153 0x80700800008030080b0080500803008000080700803008050080000803008130080d0080300800 3427858933 (by decide +kernel)

private theorem block_1185_1189 : mass 1185 1189 ≤ 842459984 :=
  certify 2 1185 0x80000803 842459984 (by decide +kernel)

private theorem block_1189_1190 : mass 1189 1190 ≤ 0 :=
  certify 0 1189 0x1d 0 (by decide +kernel)

private theorem bound_1185_1190 : mass 1185 1190 ≤ 842459984 :=
  append (by decide) (by decide) block_1185_1189 block_1189_1190

theorem cell_1153_1190 : mass 1153 1190 ≤ 4270318917 :=
  append (by decide) (by decide) block_1153_1185 bound_1185_1190

private theorem block_1190_1222 : mass 1190 1222 ≤ 3316957432 :=
  certify 5 1190 0xc0205c020000200c020000201c0200c02044020140200c020000202c0200c02014020000200c02 3316957432 (by decide +kernel)

private theorem block_1222_1226 : mass 1222 1226 ≤ 817661489 :=
  certify 2 1222 0x140200002 817661489 (by decide +kernel)

private theorem block_1226_1227 : mass 1226 1227 ≤ 0 :=
  certify 0 1226 0x2 0 (by decide +kernel)

private theorem bound_1222_1227 : mass 1222 1227 ≤ 817661489 :=
  append (by decide) (by decide) block_1222_1226 block_1226_1227

theorem cell_1190_1227 : mass 1190 1227 ≤ 4134618921 :=
  append (by decide) (by decide) block_1190_1222 bound_1222_1227

private theorem block_1227_1259 : mass 1227 1259 ≤ 3235065287 :=
  certify 5 1227 0x803008050080700803008000081d008030080b0081100803008000080500803008000080000803 3235065287 (by decide +kernel)

private theorem block_1259_1263 : mass 1259 1263 ≤ 794281176 :=
  certify 2 1259 0x80d00800 794281176 (by decide +kernel)

private theorem block_1263_1265 : mass 1263 1265 ≤ 0 :=
  certify 1 1263 0x803 0 (by decide +kernel)

private theorem block_1265_1266 : mass 1265 1266 ≤ 0 :=
  certify 0 1265 0x5 0 (by decide +kernel)

private theorem bound_1227_1263 : mass 1227 1263 ≤ 4029346463 :=
  append (by decide) (by decide) block_1227_1259 block_1259_1263

private theorem bound_1263_1266 : mass 1263 1266 ≤ 0 :=
  append (by decide) (by decide) block_1263_1265 block_1265_1266

theorem cell_1227_1266 : mass 1227 1266 ≤ 4029346463 :=
  append (by decide) (by decide) bound_1227_1263 bound_1263_1266

private theorem block_1266_1298 : mass 1266 1298 ≤ 4665767967 :=
  certify 5 1266 0x20140200c02000020000200c02014020000200c02000020000200c0204c0207c0200c0201c02 4665767967 (by decide +kernel)

private theorem block_1298_1306 : mass 1298 1306 ≤ 1536099218 :=
  certify 3 1298 0xc02000020000200c02 1536099218 (by decide +kernel)

private theorem block_1306_1307 : mass 1306 1307 ≤ 0 :=
  certify 0 1306 0x2 0 (by decide +kernel)

private theorem bound_1298_1307 : mass 1298 1307 ≤ 1536099218 :=
  append (by decide) (by decide) block_1298_1306 block_1306_1307

theorem cell_1266_1307 : mass 1266 1307 ≤ 6201867185 :=
  append (by decide) (by decide) block_1266_1298 bound_1298_1307

private theorem block_1307_1339 : mass 1307 1339 ≤ 3033842831 :=
  certify 5 1307 0x807008030081f0080b00803008000080500803008000080000803008050080d008030080700800 3033842831 (by decide +kernel)

private theorem block_1339_1347 : mass 1339 1347 ≤ 0 :=
  certify 3 1339 0x80500811008030080d 0 (by decide +kernel)

private theorem block_1347_1348 : mass 1347 1348 ≤ 0 :=
  certify 0 1347 0x3 0 (by decide +kernel)

private theorem bound_1339_1348 : mass 1339 1348 ≤ 0 :=
  append (by decide) (by decide) block_1339_1347 block_1347_1348

theorem cell_1307_1348 : mass 1307 1348 ≤ 3033842831 :=
  append (by decide) (by decide) block_1307_1339 bound_1339_1348

private theorem block_1348_1380 : mass 1348 1380 ≤ 2194614874 :=
  certify 5 1348 0x1c0200c02014020000200c02094020000200c02074020000200c0205c020140200c0201c0204c02 2194614874 (by decide +kernel)

private theorem block_1380_1388 : mass 1380 1388 ≤ 724112962 :=
  certify 3 1380 0x4c020140200c0200002 724112962 (by decide +kernel)

private theorem block_1388_1390 : mass 1388 1390 ≤ 0 :=
  certify 1 1388 0xc02 0 (by decide +kernel)

private theorem block_1390_1391 : mass 1390 1391 ≤ 0 :=
  certify 0 1390 0x2 0 (by decide +kernel)

private theorem bound_1348_1388 : mass 1348 1388 ≤ 2918727836 :=
  append (by decide) (by decide) block_1348_1380 block_1380_1388

private theorem bound_1388_1391 : mass 1388 1391 ≤ 0 :=
  append (by decide) (by decide) block_1388_1390 block_1390_1391

theorem cell_1348_1391 : mass 1348 1391 ≤ 2918727836 :=
  append (by decide) (by decide) bound_1348_1388 bound_1388_1391

private theorem block_1391_1423 : mass 1391 1423 ≤ 1424519492 :=
  certify 5 1391 0x807008030080d0080500803008110080000803008050081700803008000080b00803008070080d 1424519492 (by decide +kernel)

private theorem block_1423_1431 : mass 1423 1431 ≤ 2103301600 :=
  certify 3 1423 0x800008000080300800 2103301600 (by decide +kernel)

private theorem block_1431_1435 : mass 1431 1435 ≤ 697836707 :=
  certify 2 1431 0x80000803 697836707 (by decide +kernel)

private theorem bound_1423_1435 : mass 1423 1435 ≤ 2801138307 :=
  append (by decide) (by decide) block_1423_1431 block_1431_1435

theorem cell_1391_1435 : mass 1391 1435 ≤ 4225657799 :=
  append (by decide) (by decide) block_1391_1423 bound_1423_1435

private theorem block_1435_1467 : mass 1435 1467 ≤ 3448824119 :=
  certify 5 1435 0x8050080700803008000081f008030080000800008030080000805008030080b008000080300805 3448824119 (by decide +kernel)

private theorem block_1467_1475 : mass 1467 1475 ≤ 679809654 :=
  certify 3 1467 0x803008000080d00803 679809654 (by decide +kernel)

private theorem block_1475_1479 : mass 1475 1479 ≤ 0 :=
  certify 2 1475 0x80700805 0 (by decide +kernel)

private theorem block_1479_1481 : mass 1479 1481 ≤ 0 :=
  certify 1 1479 0x803 0 (by decide +kernel)

private theorem bound_1435_1475 : mass 1435 1475 ≤ 4128633773 :=
  append (by decide) (by decide) block_1435_1467 block_1467_1475

private theorem bound_1475_1481 : mass 1475 1481 ≤ 0 :=
  append (by decide) (by decide) block_1475_1479 block_1479_1481

theorem cell_1435_1481 : mass 1435 1481 ≤ 4128633773 :=
  append (by decide) (by decide) bound_1435_1475 bound_1475_1481

private theorem block_1481_1513 : mass 1481 1513 ≤ 4692332053 :=
  certify 5 1481 0x800008030080b00805008030081300800008030080500800008030080000800008030080000800 4692332053 (by decide +kernel)

private theorem block_1513_1521 : mass 1513 1521 ≤ 0 :=
  certify 3 1513 0x807008250080300811 0 (by decide +kernel)

private theorem block_1521_1525 : mass 1521 1525 ≤ 656598819 :=
  certify 2 1521 0x80000803 656598819 (by decide +kernel)

private theorem block_1525_1527 : mass 1525 1527 ≤ 0 :=
  certify 1 1525 0x805 0 (by decide +kernel)

private theorem block_1527_1528 : mass 1527 1528 ≤ 0 :=
  certify 0 1527 0x3 0 (by decide +kernel)

private theorem bound_1481_1521 : mass 1481 1521 ≤ 4692332053 :=
  append (by decide) (by decide) block_1481_1513 block_1513_1521

private theorem bound_1525_1528 : mass 1525 1528 ≤ 0 :=
  append (by decide) (by decide) block_1525_1527 block_1527_1528

private theorem bound_1521_1528 : mass 1521 1528 ≤ 656598819 :=
  append (by decide) (by decide) block_1521_1525 bound_1525_1528

theorem cell_1481_1528 : mass 1481 1528 ≤ 5348930872 :=
  append (by decide) (by decide) bound_1481_1521 bound_1521_1528

private theorem block_1528_1560 : mass 1528 1560 ≤ 3232185621 :=
  certify 5 1528 0x200c02014020000200c020000201c0200c020000205c0200c02074020140200c020000202c02 3232185621 (by decide +kernel)

private theorem block_1560_1576 : mass 1560 1576 ≤ 1274699332 :=
  certify 4 1560 0xc0202c020000200c02000020140200c0201c02 1274699332 (by decide +kernel)

theorem cell_1528_1576 : mass 1528 1576 ≤ 4506884953 :=
  append (by decide) (by decide) block_1528_1560 block_1560_1576

private theorem block_1576_1608 : mass 1576 1608 ≤ 3138085395 :=
  certify 5 1576 0x200c0201c020000200c02000020140200c020940201c0200c02014020000200c020000204c02 3138085395 (by decide +kernel)

private theorem block_1608_1624 : mass 1608 1624 ≤ 2476035216 :=
  certify 4 1608 0xc02000020000200c02014020000200c0200002 2476035216 (by decide +kernel)

private theorem block_1624_1626 : mass 1624 1626 ≤ 0 :=
  certify 1 1624 0x1402 0 (by decide +kernel)

private theorem bound_1608_1626 : mass 1608 1626 ≤ 2476035216 :=
  append (by decide) (by decide) block_1608_1624 block_1624_1626

theorem cell_1576_1626 : mass 1576 1626 ≤ 5614120611 :=
  append (by decide) (by decide) block_1576_1608 bound_1608_1626

private theorem block_1626_1658 : mass 1626 1658 ≤ 1829002002 :=
  certify 5 1626 0x20140200c02034020440200c020140207c0200c0202c020000200c0205c0201c0200c0200002 1829002002 (by decide +kernel)

private theorem block_1658_1674 : mass 1658 1674 ≤ 1800364110 :=
  certify 4 1658 0x1c0200c02000020000200c020000202c0200c02 1800364110 (by decide +kernel)

private theorem block_1674_1678 : mass 1674 1678 ≤ 0 :=
  certify 2 1674 0xc0201402 0 (by decide +kernel)

private theorem bound_1658_1678 : mass 1658 1678 ≤ 1800364110 :=
  append (by decide) (by decide) block_1658_1674 block_1674_1678

theorem cell_1626_1678 : mass 1626 1678 ≤ 3629366112 :=
  append (by decide) (by decide) block_1626_1658 bound_1658_1678

private theorem block_1678_1710 : mass 1678 1710 ≤ 2353661674 :=
  certify 5 1678 0x200c02014020340200c02000020000200c020000204c0200c0201c020140200c020a40205c02 2353661674 (by decide +kernel)

private theorem block_1710_1726 : mass 1710 1726 ≤ 1161440578 :=
  certify 4 1710 0xc02000020000200c02044020140200c0207402 1161440578 (by decide +kernel)

private theorem block_1726_1730 : mass 1726 1730 ≤ 0 :=
  certify 2 1726 0x1c0202c02 0 (by decide +kernel)

private theorem block_1730_1731 : mass 1730 1731 ≤ 0 :=
  certify 0 1730 0x2 0 (by decide +kernel)

private theorem bound_1678_1726 : mass 1678 1726 ≤ 3515102252 :=
  append (by decide) (by decide) block_1678_1710 block_1710_1726

private theorem bound_1726_1731 : mass 1726 1731 ≤ 0 :=
  append (by decide) (by decide) block_1726_1730 block_1730_1731

theorem cell_1678_1731 : mass 1678 1731 ≤ 3515102252 :=
  append (by decide) (by decide) bound_1678_1726 bound_1726_1731

private theorem block_1731_1763 : mass 1731 1763 ≤ 2862781921 :=
  certify 5 1731 0x803008000080700803008000081100803008000080500803008000082500803008050080000803 2862781921 (by decide +kernel)

private theorem block_1763_1779 : mass 1763 1779 ≤ 562746202 :=
  certify 4 1763 0x8000080500803008070081d008030080500829 562746202 (by decide +kernel)

private theorem block_1779_1783 : mass 1779 1783 ≤ 0 :=
  certify 2 1779 0x80d00803 0 (by decide +kernel)

private theorem block_1783_1785 : mass 1783 1785 ≤ 560852496 :=
  certify 1 1783 0x800 560852496 (by decide +kernel)

private theorem block_1785_1786 : mass 1785 1786 ≤ 0 :=
  certify 0 1785 0x3 0 (by decide +kernel)

private theorem bound_1731_1779 : mass 1731 1779 ≤ 3425528123 :=
  append (by decide) (by decide) block_1731_1763 block_1763_1779

private theorem bound_1783_1786 : mass 1783 1786 ≤ 560852496 :=
  append (by decide) (by decide) block_1783_1785 block_1785_1786

private theorem bound_1779_1786 : mass 1779 1786 ≤ 560852496 :=
  append (by decide) (by decide) block_1779_1783 bound_1783_1786

theorem cell_1731_1786 : mass 1731 1786 ≤ 3986380619 :=
  append (by decide) (by decide) bound_1731_1779 bound_1779_1786

private theorem block_1786_1818 : mass 1786 1818 ≤ 2225996785 :=
  certify 5 1786 0x5c0200c0201c020000200c02034020140200c020000201c0200c020140202c0200c020000200002 2225996785 (by decide +kernel)

private theorem block_1818_1834 : mass 1818 1834 ≤ 1094695999 :=
  certify 4 1818 0xc020000207c0200c02014020000200c0204402 1094695999 (by decide +kernel)

private theorem block_1834_1842 : mass 1834 1842 ≤ 0 :=
  certify 3 1834 0x1c0200c0202c0201402 0 (by decide +kernel)

private theorem block_1842_1843 : mass 1842 1843 ≤ 0 :=
  certify 0 1842 0x2 0 (by decide +kernel)

private theorem bound_1786_1834 : mass 1786 1834 ≤ 3320692784 :=
  append (by decide) (by decide) block_1786_1818 block_1818_1834

private theorem bound_1834_1843 : mass 1834 1843 ≤ 0 :=
  append (by decide) (by decide) block_1834_1842 block_1842_1843

theorem cell_1786_1843 : mass 1786 1843 ≤ 3320692784 :=
  append (by decide) (by decide) bound_1786_1834 bound_1834_1843

private theorem block_1843_1875 : mass 1843 1875 ≤ 2682759045 :=
  certify 5 1843 0x8000080000803008000080500803008000080b008030080500811008030082b008000080300813 2682759045 (by decide +kernel)

private theorem block_1875_1891 : mass 1875 1891 ≤ 1594343654 :=
  certify 4 1875 0x80000803008050080700803008000080000803 1594343654 (by decide +kernel)

private theorem block_1891_1899 : mass 1891 1899 ≤ 0 :=
  certify 3 1891 0x80700805008030081f 0 (by decide +kernel)

private theorem block_1899_1901 : mass 1899 1901 ≤ 0 :=
  certify 1 1899 0x803 0 (by decide +kernel)

private theorem block_1901_1902 : mass 1901 1902 ≤ 526038927 :=
  certify 0 1901 0x0 526038927 (by decide +kernel)

private theorem bound_1843_1891 : mass 1843 1891 ≤ 4277102699 :=
  append (by decide) (by decide) block_1843_1875 block_1875_1891

private theorem bound_1899_1902 : mass 1899 1902 ≤ 526038927 :=
  append (by decide) (by decide) block_1899_1901 block_1901_1902

private theorem bound_1891_1902 : mass 1891 1902 ≤ 526038927 :=
  append (by decide) (by decide) block_1891_1899 bound_1899_1902

theorem cell_1843_1902 : mass 1843 1902 ≤ 4803141626 :=
  append (by decide) (by decide) bound_1843_1891 bound_1891_1902

private theorem block_1902_1934 : mass 1902 1934 ≤ 2082319969 :=
  certify 5 1902 0x20000200c020a4020140200c020440204c0200c02014020000200c0205c020000200c0202c02 2082319969 (by decide +kernel)

private theorem block_1934_1950 : mass 1934 1950 ≤ 513083633 :=
  certify 4 1934 0x200c02014020740200c0201c020340200c02 513083633 (by decide +kernel)

private theorem block_1950_1958 : mass 1950 1958 ≤ 512557663 :=
  certify 3 1950 0x4c020140200c0200002 512557663 (by decide +kernel)

private theorem block_1958_1962 : mass 1958 1962 ≤ 0 :=
  certify 2 1958 0x940200c02 0 (by decide +kernel)

private theorem bound_1902_1950 : mass 1902 1950 ≤ 2595403602 :=
  append (by decide) (by decide) block_1902_1934 block_1934_1950

private theorem bound_1950_1962 : mass 1950 1962 ≤ 512557663 :=
  append (by decide) (by decide) block_1950_1958 block_1958_1962

theorem cell_1902_1962 : mass 1902 1962 ≤ 3107961265 :=
  append (by decide) (by decide) bound_1902_1950 bound_1950_1962

private theorem block_1962_1994 : mass 1962 1994 ≤ 2017175494 :=
  certify 5 1962 0x202c0200c02000020140200c0201c020000200c02014020000200c0202c0201c0200c0203402 2017175494 (by decide +kernel)

private theorem block_1994_2010 : mass 1994 2010 ≤ 1500252377 :=
  certify 4 1994 0x1c0200c02014020000200c02000020000200c02 1500252377 (by decide +kernel)

private theorem block_2010_2018 : mass 2010 2018 ≤ 993050864 :=
  certify 3 2010 0x20140200c0200002 993050864 (by decide +kernel)

private theorem block_2018_2022 : mass 2018 2022 ≤ 0 :=
  certify 2 2018 0xac0200c02 0 (by decide +kernel)

private theorem block_2022_2024 : mass 2022 2024 ≤ 0 :=
  certify 1 2022 0x1c02 0 (by decide +kernel)

private theorem bound_1962_2010 : mass 1962 2010 ≤ 3517427871 :=
  append (by decide) (by decide) block_1962_1994 block_1994_2010

private theorem bound_2018_2024 : mass 2018 2024 ≤ 0 :=
  append (by decide) (by decide) block_2018_2022 block_2022_2024

private theorem bound_2010_2024 : mass 2010 2024 ≤ 993050864 :=
  append (by decide) (by decide) block_2010_2018 bound_2018_2024

theorem cell_1962_2024 : mass 1962 2024 ≤ 4510478735 :=
  append (by decide) (by decide) bound_1962_2010 bound_2010_2024

private theorem block_2024_2088 : mass 2024 2088 ≤ 4371550039 :=
  certify 6 2024 0x200c02000020000200c0207c020140200c0204c020000200c02014020000200c020740202c0200c020000201c0200c0205c020140200c02034020000200c020140204c0200c02000020000200c02 4371550039 (by decide +kernel)

private theorem block_2088_2089 : mass 2088 2089 ≤ 0 :=
  certify 0 2088 0x2 0 (by decide +kernel)

theorem cell_2024_2089 : mass 2024 2089 ≤ 4371550039 :=
  append (by decide) (by decide) block_2024_2088 block_2088_2089

private theorem block_2089_2153 : mass 2089 2153 ≤ 4242705277 :=
  certify 6 2089 0x803008070081300803008000080000803008000080500803008000080000803008050080b008030080d0081d008030080000800008030080700805008030080b008000080300805008070080300800 4242705277 (by decide +kernel)

private theorem block_2153_2155 : mass 2153 2155 ≤ 464468184 :=
  certify 1 2153 0x800 464468184 (by decide +kernel)

theorem cell_2089_2155 : mass 2089 2155 ≤ 4707173461 :=
  append (by decide) (by decide) block_2089_2153 block_2153_2155

private theorem block_2155_2219 : mass 2155 2219 ≤ 2280580349 :=
  certify 6 2155 0x8030080500800008030082f0080000803008000081f008030080d0080500803008070080b00803008050082500803008000080700803008290080d008030080b008050080300800008110080300805 2280580349 (by decide +kernel)

private theorem block_2219_2223 : mass 2219 2223 ≤ 450247637 :=
  certify 2 2219 0x80000807 450247637 (by decide +kernel)

private theorem block_2223_2224 : mass 2223 2224 ≤ 0 :=
  certify 0 2223 0x3 0 (by decide +kernel)

private theorem bound_2219_2224 : mass 2219 2224 ≤ 450247637 :=
  append (by decide) (by decide) block_2219_2223 block_2223_2224

theorem cell_2155_2224 : mass 2155 2224 ≤ 2730827986 :=
  append (by decide) (by decide) block_2155_2219 bound_2219_2224

private theorem block_2224_2288 : mass 2224 2288 ≤ 3981173555 :=
  certify 6 2224 0x20140200c02000020ac0200c02014020000200c02000020000200c0207c0201c0200c02094020140200c02000020340200c02014020000200c02000020000200c0201c0205c0200c020440201402 3981173555 (by decide +kernel)

private theorem block_2288_2292 : mass 2288 2292 ≤ 0 :=
  certify 2 2288 0x740200c02 0 (by decide +kernel)

private theorem block_2292_2294 : mass 2292 2294 ≤ 436109900 :=
  certify 1 2292 0x2 436109900 (by decide +kernel)

private theorem bound_2288_2294 : mass 2288 2294 ≤ 436109900 :=
  append (by decide) (by decide) block_2288_2292 block_2292_2294

theorem cell_2224_2294 : mass 2224 2294 ≤ 4417283455 :=
  append (by decide) (by decide) block_2224_2288 bound_2288_2294

private theorem block_2294_2358 : mass 2294 2358 ≤ 3860180055 :=
  certify 6 2294 0x200c02034020000200c02000020140200c02000020000200c02014020000200c02044020340200c0205c0202c0200c0201c020140200c02000020000200c020140201c0200c0202c020000200c02 3860180055 (by decide +kernel)

private theorem block_2358_2366 : mass 2358 2366 ≤ 0 :=
  certify 3 2358 0x14020440200c0201c02 0 (by decide +kernel)

private theorem block_2366_2367 : mass 2366 2367 ≤ 0 :=
  certify 0 2366 0x2 0 (by decide +kernel)

private theorem bound_2358_2367 : mass 2358 2367 ≤ 0 :=
  append (by decide) (by decide) block_2358_2366 block_2366_2367

theorem cell_2294_2367 : mass 2294 2367 ≤ 3860180055 :=
  append (by decide) (by decide) block_2294_2358 bound_2358_2367

private theorem block_2367_2431 : mass 2367 2431 ≤ 4176616286 :=
  certify 6 2367 0x807008030080500800008030082900800008030081300800008030081d0080500803008070080000803008050080000803008000080700803008000080000803008000080500803008000081700803 4176616286 (by decide +kernel)

private theorem block_2431_2439 : mass 2431 2439 ≤ 410340583 :=
  certify 3 2431 0x80000805008030080b 410340583 (by decide +kernel)

private theorem block_2439_2441 : mass 2439 2441 ≤ 0 :=
  certify 1 2439 0x803 0 (by decide +kernel)

private theorem block_2441_2442 : mass 2441 2442 ≤ 409668169 :=
  certify 0 2441 0x0 409668169 (by decide +kernel)

private theorem bound_2367_2439 : mass 2367 2439 ≤ 4586956869 :=
  append (by decide) (by decide) block_2367_2431 block_2431_2439

private theorem bound_2439_2442 : mass 2439 2442 ≤ 409668169 :=
  append (by decide) (by decide) block_2439_2441 block_2441_2442

theorem cell_2367_2442 : mass 2367 2442 ≤ 4996625038 :=
  append (by decide) (by decide) bound_2367_2439 bound_2439_2442

private theorem block_2442_2506 : mass 2442 2506 ≤ 2428285590 :=
  certify 6 2442 0xc02000020a40200c0202c020140200c020bc0204c0200c02014020340200c02094020000200c020000201c0200c02000020140200c0205c020000200c020140202c0200c0207c020000200c0201c02 2428285590 (by decide +kernel)

private theorem block_2506_2514 : mass 2506 2514 ≤ 0 :=
  certify 3 2506 0x1c0200c020340205c02 0 (by decide +kernel)

private theorem block_2514_2518 : mass 2514 2518 ≤ 0 :=
  certify 2 2514 0xc0201402 0 (by decide +kernel)

private theorem block_2518_2520 : mass 2518 2520 ≤ 0 :=
  certify 1 2518 0x2c02 0 (by decide +kernel)

private theorem bound_2442_2514 : mass 2442 2514 ≤ 2428285590 :=
  append (by decide) (by decide) block_2442_2506 block_2506_2514

private theorem bound_2514_2520 : mass 2514 2520 ≤ 0 :=
  append (by decide) (by decide) block_2514_2518 block_2518_2520

theorem cell_2442_2520 : mass 2442 2520 ≤ 2428285590 :=
  append (by decide) (by decide) bound_2442_2514 bound_2514_2520

private theorem block_2520_2584 : mass 2520 2584 ≤ 3142005263 :=
  certify 6 2520 0xc02074020000200c020140207c0200c0201c020440200c0202c020340200c02000020140200c02000020000200c02014020000200c02000020ac0200c02044020000200c0201c020140200c0200002 3142005263 (by decide +kernel)

private theorem block_2584_2600 : mass 2584 2600 ≤ 771605054 :=
  certify 4 2584 0x5c0201c0200c02000020000200c020340201402 771605054 (by decide +kernel)

theorem cell_2520_2600 : mass 2520 2600 ≤ 3913610317 :=
  append (by decide) (by decide) block_2520_2584 block_2584_2600

private theorem block_2600_2664 : mass 2600 2664 ≤ 3032482286 :=
  certify 6 2600 0x200c02000020000200c0201c0202c0200c02000020140200c0204c0201c0200c02014020000200c0202c020940200c020ac020000200c02000020140200c0201c020000200c020140204c0200c02 3032482286 (by decide +kernel)

private theorem block_2664_2680 : mass 2664 2680 ≤ 747944099 :=
  certify 4 2664 0xc02000020140200c02000020440200c0201402 747944099 (by decide +kernel)

private theorem block_2680_2682 : mass 2680 2682 ≤ 0 :=
  certify 1 2680 0x1c02 0 (by decide +kernel)

private theorem block_2682_2683 : mass 2682 2683 ≤ 0 :=
  certify 0 2682 0x2 0 (by decide +kernel)

private theorem bound_2600_2680 : mass 2600 2680 ≤ 3780426385 :=
  append (by decide) (by decide) block_2600_2664 block_2664_2680

private theorem bound_2680_2683 : mass 2680 2683 ≤ 0 :=
  append (by decide) (by decide) block_2680_2682 block_2682_2683

theorem cell_2600_2683 : mass 2600 2683 ≤ 3780426385 :=
  append (by decide) (by decide) bound_2600_2680 bound_2680_2683

private theorem block_2683_2747 : mass 2683 2747 ≤ 4430694834 :=
  certify 6 2683 0x8030080d0080000803008070080500803008000080000803008050080700803008000080b0080300800008000080300800008050080300825008000080300805008000080300800008000080300800 4430694834 (by decide +kernel)

private theorem block_2747_2763 : mass 2747 2763 ≤ 727008746 :=
  certify 4 2747 0x80b0081f008030080500800008030080000829 727008746 (by decide +kernel)

private theorem block_2763_2767 : mass 2763 2767 ≤ 0 :=
  certify 2 2763 0x80500803 0 (by decide +kernel)

private theorem block_2767_2768 : mass 2767 2768 ≤ 361402241 :=
  certify 0 2767 0x0 361402241 (by decide +kernel)

private theorem bound_2683_2763 : mass 2683 2763 ≤ 5157703580 :=
  append (by decide) (by decide) block_2683_2747 block_2747_2763

private theorem bound_2763_2768 : mass 2763 2768 ≤ 361402241 :=
  append (by decide) (by decide) block_2763_2767 block_2767_2768

theorem cell_2683_2768 : mass 2683 2768 ≤ 5519105821 :=
  append (by decide) (by decide) bound_2683_2763 bound_2763_2768

private theorem block_2768_2832 : mass 2768 2832 ≤ 2502984410 :=
  certify 6 2768 0x4c0200c0202c020140200c0201c020000200c02014020740200c020d40201c0200c02000020000200c02000020140200c02000020000200c020140202c0200c0201c020000200c020bc020440200c02 2502984410 (by decide +kernel)

private theorem block_2832_2848 : mass 2832 2848 ≤ 1057208843 :=
  certify 4 2832 0xc02014020000200c02044020000200c0200002 1057208843 (by decide +kernel)

private theorem block_2848_2856 : mass 2848 2856 ≤ 350754122 :=
  certify 3 2848 0x140200c020000201c02 350754122 (by decide +kernel)

private theorem bound_2832_2856 : mass 2832 2856 ≤ 1407962965 :=
  append (by decide) (by decide) block_2832_2848 block_2848_2856

theorem cell_2768_2856 : mass 2768 2856 ≤ 3910947375 :=
  append (by decide) (by decide) block_2768_2832 bound_2832_2856

private theorem block_2856_2920 : mass 2856 2920 ≤ 2769503411 :=
  certify 6 2856 0xc02000020140200c020a4020000200c02014020000200c02034020000200c0202c0201c0200c02000020140200c020ac020000200c02014020340200c0204c020bc0200c0201c020000200c0200002 2769503411 (by decide +kernel)

private theorem block_2920_2936 : mass 2920 2936 ≤ 341646738 :=
  certify 4 2920 0x140201c0200c02074020000200c020940205c02 341646738 (by decide +kernel)

private theorem block_2936_2944 : mass 2936 2944 ≤ 340251787 :=
  certify 3 2936 0xc02044020000200c02 340251787 (by decide +kernel)

private theorem block_2944_2946 : mass 2944 2946 ≤ 0 :=
  certify 1 2944 0x1402 0 (by decide +kernel)

private theorem block_2946_2947 : mass 2946 2947 ≤ 0 :=
  certify 0 2946 0x2 0 (by decide +kernel)

private theorem bound_2856_2936 : mass 2856 2936 ≤ 3111150149 :=
  append (by decide) (by decide) block_2856_2920 block_2920_2936

private theorem bound_2944_2947 : mass 2944 2947 ≤ 0 :=
  append (by decide) (by decide) block_2944_2946 block_2946_2947

private theorem bound_2936_2947 : mass 2936 2947 ≤ 340251787 :=
  append (by decide) (by decide) block_2936_2944 bound_2944_2947

theorem cell_2856_2947 : mass 2856 2947 ≤ 3451401936 :=
  append (by decide) (by decide) bound_2856_2936 bound_2936_2947

private theorem block_2947_3011 : mass 2947 3011 ≤ 2354382537 :=
  certify 6 2947 0x8030081f0080500803008000080000803008050082900803008070081d00803008130080b008030080d00805008030080000800008030080500800008030080b0080000803008000080d0080300807 2354382537 (by decide +kernel)

private theorem block_3011_3027 : mass 3011 3027 ≤ 994148308 :=
  certify 4 3011 0x80500800008030080000807008030081700800 994148308 (by decide +kernel)

private theorem block_3027_3035 : mass 3027 3035 ≤ 0 :=
  certify 3 3027 0x803008070080d00803 0 (by decide +kernel)

private theorem block_3035_3039 : mass 3035 3039 ≤ 329272309 :=
  certify 2 3035 0x80000805 329272309 (by decide +kernel)

private theorem block_3039_3040 : mass 3039 3040 ≤ 0 :=
  certify 0 3039 0x3 0 (by decide +kernel)

private theorem bound_2947_3027 : mass 2947 3027 ≤ 3348530845 :=
  append (by decide) (by decide) block_2947_3011 block_3011_3027

private theorem bound_3035_3040 : mass 3035 3040 ≤ 329272309 :=
  append (by decide) (by decide) block_3035_3039 block_3039_3040

private theorem bound_3027_3040 : mass 3027 3040 ≤ 329272309 :=
  append (by decide) (by decide) block_3027_3035 bound_3035_3040

theorem cell_2947_3040 : mass 2947 3040 ≤ 3677803154 :=
  append (by decide) (by decide) bound_2947_3027 bound_3027_3040

private theorem block_3040_3104 : mass 3040 3104 ≤ 2282427252 :=
  certify 6 3040 0x740201c0200c0204c020140200c0202c020000200c02014020000200c02000020440200c0201c020940200c02000020140200c020000201c0200c02014020ac0200c020000202c0200c020440200002 2282427252 (by decide +kernel)

private theorem block_3104_3136 : mass 3104 3136 ≤ 962672539 :=
  certify 5 3104 0xc020340207c0200c020d4020140200c02000020000200c020140202c0200c02000020340200c02 962672539 (by decide +kernel)

private theorem block_3136_3137 : mass 3136 3137 ≤ 0 :=
  certify 0 3136 0x2 0 (by decide +kernel)

private theorem bound_3104_3137 : mass 3104 3137 ≤ 962672539 :=
  append (by decide) (by decide) block_3104_3136 block_3136_3137

theorem cell_3040_3137 : mass 3040 3137 ≤ 3245099791 :=
  append (by decide) (by decide) block_3040_3104 bound_3104_3137

private theorem block_3137_3201 : mass 3137 3201 ≤ 2207767294 :=
  certify 6 3137 0x80700817008030081f0080000803008000080500803008000080b00803008050081300803008000080000803008000081d00803008070080500803008170082f008030080500807008030082b00800 2207767294 (by decide +kernel)

private theorem block_3201_3233 : mass 3201 3233 ≤ 1554835476 :=
  certify 5 3201 0x8030080000807008030080b00800008030080000805008030080d0080000803008050080000803 1554835476 (by decide +kernel)

private theorem block_3233_3235 : mass 3233 3235 ≤ 0 :=
  certify 1 3233 0x835 0 (by decide +kernel)

private theorem block_3235_3236 : mass 3235 3236 ≤ 0 :=
  certify 0 3235 0x5 0 (by decide +kernel)

private theorem bound_3137_3233 : mass 3137 3233 ≤ 3762602770 :=
  append (by decide) (by decide) block_3137_3201 block_3201_3233

private theorem bound_3233_3236 : mass 3233 3236 ≤ 0 :=
  append (by decide) (by decide) block_3233_3235 block_3235_3236

theorem cell_3137_3236 : mass 3137 3236 ≤ 3762602770 :=
  append (by decide) (by decide) bound_3137_3233 bound_3233_3236

private theorem block_3236_3300 : mass 3236 3300 ≤ 1837718876 :=
  certify 6 3236 0x200c02014020940200c0202c0204c0200c0201c020440200c02074020140200c020000201c0200c02014020340200c02000020000200c02000020000200c02044020140200c0201c020a40200c02 1837718876 (by decide +kernel)

private theorem block_3300_3332 : mass 3300 3332 ≤ 2109997728 :=
  certify 5 3300 0x20000200c02014020000200c020000207c0200c020000201c0200c02000020140200c0200002 2109997728 (by decide +kernel)

private theorem block_3332_3336 : mass 3332 3336 ≤ 0 :=
  certify 2 3332 0x140200c02 0 (by decide +kernel)

private theorem block_3336_3338 : mass 3336 3338 ≤ 0 :=
  certify 1 3336 0xbc02 0 (by decide +kernel)

private theorem block_3338_3339 : mass 3338 3339 ≤ 0 :=
  certify 0 3338 0x2 0 (by decide +kernel)

private theorem bound_3236_3332 : mass 3236 3332 ≤ 3947716604 :=
  append (by decide) (by decide) block_3236_3300 block_3300_3332

private theorem bound_3336_3339 : mass 3336 3339 ≤ 0 :=
  append (by decide) (by decide) block_3336_3338 block_3338_3339

private theorem bound_3332_3339 : mass 3332 3339 ≤ 0 :=
  append (by decide) (by decide) block_3332_3336 bound_3336_3339

theorem cell_3236_3339 : mass 3236 3339 ≤ 3947716604 :=
  append (by decide) (by decide) bound_3236_3332 bound_3332_3339

private theorem block_3339_3403 : mass 3339 3403 ≤ 2376236105 :=
  certify 6 3339 0x813008030082b00805008030080000800008030080500811008030081f0080b00803008000080000803008070080500803008000080000803008050080700803008110080000803008000080d00803 2376236105 (by decide +kernel)

private theorem block_3403_3435 : mass 3403 3435 ≤ 877801136 :=
  certify 5 3403 0x8000082f008030081700805008030080b0080d0080300805008000080300807008000080300829 877801136 (by decide +kernel)

private theorem block_3435_3443 : mass 3435 3443 ≤ 0 :=
  certify 3 3435 0x803008130080700803 0 (by decide +kernel)

private theorem block_3443_3445 : mass 3443 3445 ≤ 0 :=
  certify 1 3443 0x80b 0 (by decide +kernel)

private theorem bound_3339_3435 : mass 3339 3435 ≤ 3254037241 :=
  append (by decide) (by decide) block_3339_3403 block_3403_3435

private theorem bound_3435_3445 : mass 3435 3445 ≤ 0 :=
  append (by decide) (by decide) block_3435_3443 block_3443_3445

theorem cell_3339_3445 : mass 3339 3445 ≤ 3254037241 :=
  append (by decide) (by decide) bound_3339_3435 bound_3435_3445

private theorem block_3445_3509 : mass 3445 3509 ≤ 2305856200 :=
  certify 6 3445 0x803008050081f00803008000080d008030080700800008030080b00805008030083b008070080300805008170080300800008000080300800008000080300800008050080300807008000080300805 2305856200 (by decide +kernel)

private theorem block_3509_3541 : mass 3509 3541 ≤ 1701657117 :=
  certify 5 3509 0x800008030080500800008030080000800008030080d0080700803008000080500803008000080b 1701657117 (by decide +kernel)

private theorem block_3541_3549 : mass 3541 3549 ≤ 564334491 :=
  certify 3 3541 0x800008050080300800 564334491 (by decide +kernel)

private theorem block_3549_3553 : mass 3549 3553 ≤ 0 :=
  certify 2 3549 0x83500803 0 (by decide +kernel)

private theorem block_3553_3555 : mass 3553 3555 ≤ 0 :=
  certify 1 3553 0x80b 0 (by decide +kernel)

private theorem bound_3445_3541 : mass 3445 3541 ≤ 4007513317 :=
  append (by decide) (by decide) block_3445_3509 block_3509_3541

private theorem bound_3549_3555 : mass 3549 3555 ≤ 0 :=
  append (by decide) (by decide) block_3549_3553 block_3553_3555

private theorem bound_3541_3555 : mass 3541 3555 ≤ 564334491 :=
  append (by decide) (by decide) block_3541_3549 bound_3549_3555

theorem cell_3445_3555 : mass 3445 3555 ≤ 4571847808 :=
  append (by decide) (by decide) bound_3445_3541 bound_3541_3555

private theorem block_3555_3619 : mass 3555 3619 ≤ 2509302706 :=
  certify 6 3555 0x800008030080000817008030080000805008030080d0083b00803008050080000803008250081100803008000080000803008070080500803008000082b00803008050080700803008000080000803 2509302706 (by decide +kernel)

private theorem block_3619_3651 : mass 3619 3651 ≤ 1100871502 :=
  certify 5 3619 0x8290080700803008000080b0080300800008050080300800008130080300805008000080300807 1100871502 (by decide +kernel)

private theorem block_3651_3667 : mass 3651 3667 ≤ 273298716 :=
  certify 4 3651 0x80500803008070080000803008050080d00803 273298716 (by decide +kernel)

private theorem block_3667_3668 : mass 3667 3668 ≤ 0 :=
  certify 0 3667 0x13 0 (by decide +kernel)

private theorem bound_3555_3651 : mass 3555 3651 ≤ 3610174208 :=
  append (by decide) (by decide) block_3555_3619 block_3619_3651

private theorem bound_3651_3668 : mass 3651 3668 ≤ 273298716 :=
  append (by decide) (by decide) block_3651_3667 block_3667_3668

theorem cell_3555_3668 : mass 3555 3668 ≤ 3883472924 :=
  append (by decide) (by decide) bound_3555_3651 bound_3651_3668

private theorem block_3668_3732 : mass 3668 3732 ≤ 2435055563 :=
  certify 6 3668 0x1c0200c02000020140200c020f4020000200c02014020bc0200c020000202c0200c0201c020000200c02000020140200c020000201c0200c02014020740200c02034020000200c02000020000200c02 2435055563 (by decide +kernel)

private theorem block_3732_3764 : mass 3732 3764 ≤ 801218985 :=
  certify 5 3732 0xd4020000200c02034020140200c0202c0205c0200c020140204c0200c02000020940200c0200002 801218985 (by decide +kernel)

private theorem block_3764_3780 : mass 3764 3780 ≤ 795405871 :=
  certify 4 3764 0x200c020140201c0200c02000020000200c02 795405871 (by decide +kernel)

private theorem block_3780_3784 : mass 3780 3784 ≤ 0 :=
  certify 2 3780 0xc0204c02 0 (by decide +kernel)

private theorem bound_3668_3764 : mass 3668 3764 ≤ 3236274548 :=
  append (by decide) (by decide) block_3668_3732 block_3732_3764

private theorem bound_3764_3784 : mass 3764 3784 ≤ 795405871 :=
  append (by decide) (by decide) block_3764_3780 block_3780_3784

theorem cell_3668_3784 : mass 3668 3784 ≤ 4031680419 :=
  append (by decide) (by decide) bound_3668_3764 bound_3764_3784

private theorem block_3784_3848 : mass 3784 3848 ≤ 1834081012 :=
  certify 6 3784 0x20140200c0205c0202c0200c02014020000200c0201c020ac0200c02000020000200c0202c020140200c02094020340200c02014020000200c02074020000200c02000020440200c0201c0201402 1834081012 (by decide +kernel)

private theorem block_3848_3880 : mass 3848 3880 ≤ 1036008394 :=
  certify 5 3848 0xc02000020140200c0201c020d40200c02014020000200c020440201c0200c02000020000200c02 1036008394 (by decide +kernel)

private theorem block_3880_3896 : mass 3880 3896 ≤ 514801062 :=
  certify 4 3880 0x14020440200c02000020340200c0202c0200002 514801062 (by decide +kernel)

private theorem block_3896_3904 : mass 3896 3904 ≤ 0 :=
  certify 3 3896 0xc020bc0201c0200c02 0 (by decide +kernel)

private theorem block_3904_3905 : mass 3904 3905 ≤ 0 :=
  certify 0 3904 0x2 0 (by decide +kernel)

private theorem bound_3784_3880 : mass 3784 3880 ≤ 2870089406 :=
  append (by decide) (by decide) block_3784_3848 block_3848_3880

private theorem bound_3896_3905 : mass 3896 3905 ≤ 0 :=
  append (by decide) (by decide) block_3896_3904 block_3904_3905

private theorem bound_3880_3905 : mass 3880 3905 ≤ 514801062 :=
  append (by decide) (by decide) block_3880_3896 bound_3896_3905

theorem cell_3784_3905 : mass 3784 3905 ≤ 3384890468 :=
  append (by decide) (by decide) bound_3784_3880 bound_3880_3905

private theorem block_3905_3969 : mass 3905 3969 ≤ 2544967981 :=
  certify 6 3905 0x8000080500803008110082500803008050083b008030080b00800008030080000807008030081f00805008030080000800008030080500800008030080000800008030080700800008030080000805 2544967981 (by decide +kernel)

private theorem block_3969_4001 : mass 3969 4001 ≤ 250689396 :=
  certify 5 3969 0x8030080700805008030080d00800008030080500807008030081700829008030081d0080b00803 250689396 (by decide +kernel)

private theorem block_4001_4017 : mass 4001 4017 ≤ 998503555 :=
  certify 4 4001 0x80500800008030081300800008030080000800 998503555 (by decide +kernel)

private theorem block_4017_4025 : mass 4017 4025 ≤ 497512469 :=
  certify 3 4017 0x803008000080000803 497512469 (by decide +kernel)

private theorem block_4025_4029 : mass 4025 4029 ≤ 248323815 :=
  certify 2 4025 0x80000805 248323815 (by decide +kernel)

private theorem bound_3905_4001 : mass 3905 4001 ≤ 2795657377 :=
  append (by decide) (by decide) block_3905_3969 block_3969_4001

private theorem bound_4017_4029 : mass 4017 4029 ≤ 745836284 :=
  append (by decide) (by decide) block_4017_4025 block_4025_4029

private theorem bound_4001_4029 : mass 4001 4029 ≤ 1744339839 :=
  append (by decide) (by decide) block_4001_4017 bound_4017_4029

theorem cell_3905_4029 : mass 3905 4029 ≤ 4539997216 :=
  append (by decide) (by decide) bound_3905_4001 bound_4001_4029

private theorem block_4029_4157 : mass 4029 4157 ≤ 3415807683 :=
  certify 7 4029 0x8030080000807008030080b0080500803008290080000803008050080000803008000080000803008070080d00803008170080500803008000080700803008050080b008030080000811008030080000800008030083d00805008030080700800008030080500800008030080d0080700803008110081f00803008000080500803008000080000803008050080d00803008070080b00803008250081d00803 3415807683 (by decide +kernel)

theorem cell_4029_4157 : mass 4029 4157 ≤ 3415807683 := block_4029_4157

private theorem block_4157_4285 : mass 4157 4285 ≤ 4020623806 :=
  certify 7 4157 0x800008030080b0080700803008000080000803008110080500803008000080000803008050080000803008070081f008030080000800008030081300805008030080000800008030080500829008030080000800008030080b0080000803008070080500803008000080d008030080500807008030083b00835008030082f00825008030080000805008030082b0080b008030080500817008030080000800 4020623806 (by decide +kernel)

private theorem block_4285_4289 : mass 4285 4289 ≤ 0 :=
  certify 2 4285 0x80300805 0 (by decide +kernel)

theorem cell_4157_4289 : mass 4157 4289 ≤ 4020623806 :=
  append (by decide) (by decide) block_4157_4285 block_4285_4289

private theorem block_4289_4417 : mass 4289 4417 ≤ 2757328916 :=
  certify 7 4289 0x805008030080b00800008030080500807008030083500800008030081700800008030082900805008030080d0081d00803008050080000803008110080b00803008000080700803008000080500803008130080000803008050082b00803008000080000803008070083d008030080000805008030081d00807008030080500813008030081f0083b008030080d0080b008030080000805008030080700800 2757328916 (by decide +kernel)

private theorem block_4417_4425 : mass 4417 4425 ≤ 452284058 :=
  certify 3 4417 0x800008000080300807 452284058 (by decide +kernel)

theorem cell_4289_4425 : mass 4289 4425 ≤ 3209612974 :=
  append (by decide) (by decide) block_4289_4417 block_4417_4425

private theorem block_4425_4553 : mass 4425 4553 ≤ 3338921253 :=
  certify 7 4425 0x8030080000800008030080700813008030080d0080500803008170080700803008050080000803008000080000803008000080d00803008000080500803008070080b008030080500800008030084300807008030080000800008030080b00805008030081100829008030080500800008030080700800008030083d0080000803008000080500803008000081700803008050080b008030082b0081300803 3338921253 (by decide +kernel)

private theorem block_4553_4561 : mass 4553 4561 ≤ 0 :=
  certify 3 4553 0x82f00803008050081d 0 (by decide +kernel)

private theorem block_4561_4565 : mass 4561 4565 ≤ 219250165 :=
  certify 2 4561 0x80300800 219250165 (by decide +kernel)

private theorem block_4565_4566 : mass 4565 4566 ≤ 0 :=
  certify 0 4565 0x5 0 (by decide +kernel)

private theorem bound_4425_4561 : mass 4425 4561 ≤ 3338921253 :=
  append (by decide) (by decide) block_4425_4553 block_4553_4561

private theorem bound_4561_4566 : mass 4561 4566 ≤ 219250165 :=
  append (by decide) (by decide) block_4561_4565 block_4565_4566

theorem cell_4425_4566 : mass 4425 4566 ≤ 3558171418 :=
  append (by decide) (by decide) bound_4425_4561 bound_4561_4566

private theorem block_4566_4694 : mass 4566 4694 ≤ 3452944426 :=
  certify 7 4566 0x34020000200c020ac020140200c0207c020000200c02014020000200c0201c020340200c02000020ec0200c02000020140200c02000020000200c02014020000200c02000020000200c020a40202c0200c0201c020140200c020000207c0200c020140201c0200c0202c020440200c02000020ac0200c02000020140200c02000020340200c02014020000200c0204c0205c0200c020440201c0200c0200002 3452944426 (by decide +kernel)

private theorem block_4694_4710 : mass 4694 4710 ≤ 212630237 :=
  certify 4 4694 0x440200c02014020000200c020940201c0200c02 212630237 (by decide +kernel)

private theorem block_4710_4711 : mass 4710 4711 ≤ 0 :=
  certify 0 4710 0x2 0 (by decide +kernel)

private theorem bound_4694_4711 : mass 4694 4711 ≤ 212630237 :=
  append (by decide) (by decide) block_4694_4710 block_4710_4711

theorem cell_4566_4711 : mass 4566 4711 ≤ 3665574663 :=
  append (by decide) (by decide) block_4566_4694 bound_4694_4711

private theorem block_4711_4839 : mass 4711 4839 ≤ 3141357473 :=
  certify 7 4711 0x8070080500803008000080b008030080500807008030083d00800008030080000811008030080b00805008030080000800008030080500800008030080000800008030080000807008030081100805008030080d0081300803008050080b008030080000843008030080700800008030082f00805008030080b0080700803008050080000803008000081d0080300800008000080300835008050080300807 3141357473 (by decide +kernel)

private theorem block_4839_4855 : mass 4839 4855 ≤ 0 :=
  certify 4 4839 0x817008030080d00825008030081d0082f00803 0 (by decide +kernel)

private theorem block_4855_4859 : mass 4855 4859 ≤ 0 :=
  certify 2 4855 0x80300805 0 (by decide +kernel)

private theorem block_4859_4860 : mass 4859 4860 ≤ 0 :=
  certify 0 4859 0x2b 0 (by decide +kernel)

private theorem bound_4711_4855 : mass 4711 4855 ≤ 3141357473 :=
  append (by decide) (by decide) block_4711_4839 block_4839_4855

private theorem bound_4855_4860 : mass 4855 4860 ≤ 0 :=
  append (by decide) (by decide) block_4855_4859 block_4859_4860

theorem cell_4711_4860 : mass 4711 4860 ≤ 3141357473 :=
  append (by decide) (by decide) bound_4711_4855 bound_4855_4860

private theorem block_4860_4988 : mass 4860 4988 ≤ 3449829642 :=
  certify 7 4860 0x20140200c02044020340200c02014020000200c02000020000200c0201c0202c0200c02000020140200c020000201c0200c02014020000200c0202c020000200c02000020000200c02034020140200c0201c020000200c02014020440200c020000201c0200c02000020340200c020ec020140200c0210c020000200c020140204c0200c0201c020000200c0202c020000200c0207c020140200c0200002 3449829642 (by decide +kernel)

private theorem block_4988_5004 : mass 4988 5004 ≤ 600200474 :=
  certify 4 4988 0x200c020000204c0200c020000201c0200c02 600200474 (by decide +kernel)

private theorem block_5004_5012 : mass 5004 5012 ≤ 399201613 :=
  certify 3 5004 0x20000200c0201402 399201613 (by decide +kernel)

private theorem block_5012_5014 : mass 5012 5014 ≤ 0 :=
  certify 1 5012 0xc02 0 (by decide +kernel)

private theorem block_5014_5015 : mass 5014 5015 ≤ 0 :=
  certify 0 5014 0x2 0 (by decide +kernel)

private theorem bound_4860_5004 : mass 4860 5004 ≤ 4050030116 :=
  append (by decide) (by decide) block_4860_4988 block_4988_5004

private theorem bound_5012_5015 : mass 5012 5015 ≤ 0 :=
  append (by decide) (by decide) block_5012_5014 block_5014_5015

private theorem bound_5004_5015 : mass 5004 5015 ≤ 399201613 :=
  append (by decide) (by decide) block_5004_5012 bound_5012_5015

theorem cell_4860_5015 : mass 4860 5015 ≤ 4449231729 :=
  append (by decide) (by decide) bound_4860_5004 bound_5004_5015

private theorem block_5015_5143 : mass 5015 5143 ≤ 2561602907 :=
  certify 7 5015 0x835008030080b0080500803008070081700803008050082f00803008000080700803008000081300803008000080500803008000080000803008050080b008030080700800008030080d00800008030080000805008030080b0082500803008050083d00803008000080d008030081f00800008030080700805008030084700800008030080500807008030082f0080b008030080000800008030081d00805 2561602907 (by decide +kernel)

private theorem block_5143_5159 : mass 5143 5159 ≤ 388349647 :=
  certify 4 5143 0x80300805008000080300813008000080300825 388349647 (by decide +kernel)

private theorem block_5159_5167 : mass 5159 5167 ≤ 0 :=
  certify 3 5159 0x805008030080d00807 0 (by decide +kernel)

private theorem block_5167_5171 : mass 5167 5171 ≤ 193535901 :=
  certify 2 5167 0x80300800 193535901 (by decide +kernel)

private theorem block_5171_5173 : mass 5171 5173 ≤ 193386193 :=
  certify 1 5171 0x800 193386193 (by decide +kernel)

private theorem block_5173_5174 : mass 5173 5174 ≤ 0 :=
  certify 0 5173 0x7 0 (by decide +kernel)

private theorem bound_5143_5167 : mass 5143 5167 ≤ 388349647 :=
  append (by decide) (by decide) block_5143_5159 block_5159_5167

private theorem bound_5015_5167 : mass 5015 5167 ≤ 2949952554 :=
  append (by decide) (by decide) block_5015_5143 bound_5143_5167

private theorem bound_5171_5174 : mass 5171 5174 ≤ 193386193 :=
  append (by decide) (by decide) block_5171_5173 block_5173_5174

private theorem bound_5167_5174 : mass 5167 5174 ≤ 386922094 :=
  append (by decide) (by decide) block_5167_5171 bound_5171_5174

theorem cell_5015_5174 : mass 5015 5174 ≤ 3336874648 :=
  append (by decide) (by decide) bound_5015_5167 bound_5167_5174

private theorem block_5174_5302 : mass 5174 5302 ≤ 2482020616 :=
  certify 7 5174 0xc0201c020000200c0210c0202c0200c02044020140200c02000020000200c02014020000200c0202c0205c0200c0204c020000200c0201c020140200c020ec020740200c020140201c0200c02034020000200c02000020000200c02000020140200c0205c020440200c02014020340200c02000020a40200c0202c0201c0200c02000020140200c02074020000200c020140211c0200c020000207c0200c02 2482020616 (by decide +kernel)

private theorem block_5302_5334 : mass 5302 5334 ≤ 752307604 :=
  certify 5 5302 0x200c021240201c0200c02000020440200c02034020140200c020bc020000200c020140200002 752307604 (by decide +kernel)

private theorem block_5334_5338 : mass 5334 5338 ≤ 0 :=
  certify 2 5334 0xc0201402 0 (by decide +kernel)

private theorem block_5338_5339 : mass 5338 5339 ≤ 0 :=
  certify 0 5338 0x2 0 (by decide +kernel)

private theorem bound_5174_5334 : mass 5174 5334 ≤ 3234328220 :=
  append (by decide) (by decide) block_5174_5302 block_5302_5334

private theorem bound_5334_5339 : mass 5334 5339 ≤ 0 :=
  append (by decide) (by decide) block_5334_5338 block_5338_5339

theorem cell_5174_5339 : mass 5174 5339 ≤ 3234328220 :=
  append (by decide) (by decide) bound_5174_5334 bound_5334_5339

private theorem block_5339_5467 : mass 5339 5467 ≤ 2773928680 :=
  certify 7 5339 0x805008030082b0083500803008050080700803008000080d00803008000080000803008000080500803008000083d00803008050080b008030080000800008030080000807008030080000805008030080b0080000803008050080000803008110080000803008070080000803008130080500803008290080700803008050081f00803008170080b008030083500800008030080000805008030080700813 2773928680 (by decide +kernel)

private theorem block_5467_5499 : mass 5467 5499 ≤ 730260614 :=
  certify 5 5467 0x8170080500803008110080b008030080500800008030080000800008030080d008000080300807 730260614 (by decide +kernel)

private theorem block_5499_5507 : mass 5499 5507 ≤ 363504193 :=
  certify 3 5499 0x803008000080000803 363504193 (by decide +kernel)

private theorem block_5507_5508 : mass 5507 5508 ≤ 181587072 :=
  certify 0 5507 0x0 181587072 (by decide +kernel)

private theorem bound_5339_5499 : mass 5339 5499 ≤ 3504189294 :=
  append (by decide) (by decide) block_5339_5467 block_5467_5499

private theorem bound_5499_5508 : mass 5499 5508 ≤ 545091265 :=
  append (by decide) (by decide) block_5499_5507 block_5507_5508

theorem cell_5339_5508 : mass 5339 5508 ≤ 4049280559 :=
  append (by decide) (by decide) bound_5339_5499 bound_5499_5508

private theorem block_5508_5636 : mass 5508 5636 ≤ 1978641576 :=
  certify 7 5508 0x14020ac0200c02034020440200c020000201c0200c020a4020140200c0207c0211c0200c02014020340200c0202c020740200c0201c020000200c02094020140200c020000201c0200c02014020000200c020000204c0200c020000210c0200c02000020140200c0201c0207c0200c020140205c0200c020740201c0200c0202c020000200c02000020140200c02000020000200c02014020940200c0201c02 1978641576 (by decide +kernel)

private theorem block_5636_5668 : mass 5636 5668 ≤ 1239033982 :=
  certify 5 5636 0xc020140201c0200c02000020000200c02000020000200c02000020140200c02000020000200c02 1239033982 (by decide +kernel)

private theorem block_5668_5676 : mass 5668 5676 ≤ 176397954 :=
  certify 3 5668 0x140200c020d40200002 176397954 (by decide +kernel)

private theorem block_5676_5680 : mass 5676 5680 ≤ 0 :=
  certify 2 5676 0xc0201c02 0 (by decide +kernel)

private theorem block_5680_5682 : mass 5680 5682 ≤ 0 :=
  certify 1 5680 0x3402 0 (by decide +kernel)

private theorem block_5682_5683 : mass 5682 5683 ≤ 0 :=
  certify 0 5682 0x2 0 (by decide +kernel)

private theorem bound_5636_5676 : mass 5636 5676 ≤ 1415431936 :=
  append (by decide) (by decide) block_5636_5668 block_5668_5676

private theorem bound_5508_5676 : mass 5508 5676 ≤ 3394073512 :=
  append (by decide) (by decide) block_5508_5636 bound_5636_5676

private theorem bound_5680_5683 : mass 5680 5683 ≤ 0 :=
  append (by decide) (by decide) block_5680_5682 block_5682_5683

private theorem bound_5676_5683 : mass 5676 5683 ≤ 0 :=
  append (by decide) (by decide) block_5676_5680 bound_5680_5683

theorem cell_5508_5683 : mass 5508 5683 ≤ 3394073512 :=
  append (by decide) (by decide) bound_5508_5676 bound_5676_5683

private theorem block_5683_5811 : mass 5683 5811 ≤ 2612614809 :=
  certify 7 5683 0x82500800008030080700800008030080b0080500803008000080700803008050080000803008000083500803008170081d00803008490080500803008070080d00803008050080b008030080000807008030080000800008030080000805008030080b0081100803008050083b008030080700800008030081d00800008030080d0080500803008000082900803008050080000803008000080b0080300800 2612614809 (by decide +kernel)

private theorem block_5811_5843 : mass 5811 5843 ≤ 686697102 :=
  certify 5 5811 0x803008000080d00803008130080700803008000080500803008000080b00803008050080000803 686697102 (by decide +kernel)

private theorem block_5843_5859 : mass 5843 5859 ≤ 683761185 :=
  certify 4 5843 0x80000805008030080000800008030080500800 683761185 (by decide +kernel)

private theorem block_5859_5863 : mass 5859 5863 ≤ 170619349 :=
  certify 2 5859 0x80000803 170619349 (by decide +kernel)

private theorem block_5863_5864 : mass 5863 5864 ≤ 0 :=
  certify 0 5863 0xb 0 (by decide +kernel)

private theorem bound_5683_5843 : mass 5683 5843 ≤ 3299311911 :=
  append (by decide) (by decide) block_5683_5811 block_5811_5843

private theorem bound_5859_5864 : mass 5859 5864 ≤ 170619349 :=
  append (by decide) (by decide) block_5859_5863 block_5863_5864

private theorem bound_5843_5864 : mass 5843 5864 ≤ 854380534 :=
  append (by decide) (by decide) block_5843_5859 bound_5859_5864

theorem cell_5683_5864 : mass 5683 5864 ≤ 4153692445 :=
  append (by decide) (by decide) bound_5683_5843 bound_5843_5864

private theorem block_5864_5992 : mass 5864 5992 ≤ 2028089356 :=
  certify 7 5864 0xc020d4020000200c0207c020000200c020ac020140200c0201c020bc0200c020140210c0200c020ec0201c0200c020000202c0200c0204c020140200c02034020000200c02014020440200c0201c020000200c020000207c0200c020f4020140200c0205c0204c0200c02014020000200c02044020000200c0211c020ac0200c0201c020140200c02000020000200c020140201c0200c02000020000200c02 2028089356 (by decide +kernel)

private theorem block_5992_6024 : mass 5992 6024 ≤ 332834120 :=
  certify 5 5992 0x4c0200c020340202c0200c0201c020000200c02000020140200c020440201c0200c020140203402 332834120 (by decide +kernel)

private theorem block_6024_6040 : mass 6024 6040 ≤ 331510175 :=
  certify 4 6024 0xc02000020140200c02094020000200c0201402 331510175 (by decide +kernel)

private theorem block_6040_6048 : mass 6040 6048 ≤ 330851981 :=
  certify 3 6040 0x200c020000201c02 330851981 (by decide +kernel)

private theorem block_6048_6050 : mass 6048 6050 ≤ 0 :=
  certify 1 6048 0x5c02 0 (by decide +kernel)

private theorem bound_5864_6024 : mass 5864 6024 ≤ 2360923476 :=
  append (by decide) (by decide) block_5864_5992 block_5992_6024

private theorem bound_6040_6050 : mass 6040 6050 ≤ 330851981 :=
  append (by decide) (by decide) block_6040_6048 block_6048_6050

private theorem bound_6024_6050 : mass 6024 6050 ≤ 662362156 :=
  append (by decide) (by decide) block_6024_6040 bound_6040_6050

theorem cell_5864_6050 : mass 5864 6050 ≤ 3023285632 :=
  append (by decide) (by decide) bound_5864_6024 bound_6024_6050

private theorem block_6050_6178 : mass 6050 6178 ≤ 2454244446 :=
  certify 7 6050 0xc02014020000200c0207c0201c0200c02000020f40200c020bc020140200c020000202c0200c02014020000200c0201c020440200c02000020000200c0202c020140200c02000020740200c02014020000200c020a40207c0200c02044020000200c0201c020140200c02000020000200c020140201c0200c02000020ec0200c02000020340200c02000020140200c0202c021240200c02014020000200c02 2454244446 (by decide +kernel)

private theorem block_6178_6242 : mass 6178 6242 ≤ 1127036293 :=
  certify 6 6178 0x13c020440200c020140205c0200c02000020340200c0201c020000200c02000020140200c020000201c0200c02014020000200c02000020000200c0202c020a40200c0205c020140200c0201c0209402 1127036293 (by decide +kernel)

private theorem block_6242_6243 : mass 6242 6243 ≤ 0 :=
  certify 0 6242 0x2 0 (by decide +kernel)

private theorem bound_6178_6243 : mass 6178 6243 ≤ 1127036293 :=
  append (by decide) (by decide) block_6178_6242 block_6242_6243

theorem cell_6050_6243 : mass 6050 6243 ≤ 3581280739 :=
  append (by decide) (by decide) block_6050_6178 bound_6178_6243

private theorem block_6243_6371 : mass 6243 6371 ≤ 3011676279 :=
  certify 7 6243 0x803008000080500803008000080000803008050080000803008070080b008030080000811008030080000805008030080d00800008030080500800008030084700800008030083b00800008030080700805008030080000800008030080500807008030081300800008030083d0080b008030080000805008030080000800008030080500800008030080b00800008030080d0080700803008000080500803 3011676279 (by decide +kernel)

private theorem block_6371_6435 : mass 6371 6435 ≤ 937851224 :=
  certify 6 6371 0x8070083b00803008000080500803008000080700803008050080b008030080d0082b00803008130082500803008000080500803008070080000803008050080d008030080000807008030080000817 937851224 (by decide +kernel)

private theorem block_6435_6439 : mass 6435 6439 ≤ 0 :=
  certify 2 6435 0x82900803 0 (by decide +kernel)

private theorem block_6439_6441 : mass 6439 6441 ≤ 0 :=
  certify 1 6439 0x82f 0 (by decide +kernel)

private theorem bound_6243_6435 : mass 6243 6435 ≤ 3949527503 :=
  append (by decide) (by decide) block_6243_6371 block_6371_6435

private theorem bound_6435_6441 : mass 6435 6441 ≤ 0 :=
  append (by decide) (by decide) block_6435_6439 block_6439_6441

theorem cell_6243_6441 : mass 6243 6441 ≤ 3949527503 :=
  append (by decide) (by decide) bound_6243_6435 bound_6435_6441

private theorem block_6441_6569 : mass 6441 6569 ≤ 1844380341 :=
  certify 7 6441 0x803008050080000803008070084f008030080000800008030080000805008030081f0080d00803008050082f00803008000083d008030080b00800008030080700805008030081100817008030080500807008030084300849008030082b00800008030080d0080500803008000080b00803008050080000803008000081d008030081700807008030080b0080500803008000080000803008050081100803 1844380341 (by decide +kernel)

private theorem block_6569_6633 : mass 6569 6633 ≤ 1062384569 :=
  certify 6 6569 0x8130080700803008050082500803008000080d00803008110080b008030080000805008030080700800008030080500813008030080b00807008030081d00800008030080000805008030080000800 1062384569 (by decide +kernel)

private theorem block_6633_6641 : mass 6633 6641 ≤ 150670484 :=
  certify 3 6633 0x803008000080500803 150670484 (by decide +kernel)

private theorem block_6641_6645 : mass 6641 6645 ≤ 0 :=
  certify 2 6641 0x8070081d 0 (by decide +kernel)

private theorem block_6645_6646 : mass 6645 6646 ≤ 0 :=
  certify 0 6645 0x3 0 (by decide +kernel)

private theorem bound_6441_6633 : mass 6441 6633 ≤ 2906764910 :=
  append (by decide) (by decide) block_6441_6569 block_6569_6633

private theorem bound_6641_6646 : mass 6641 6646 ≤ 0 :=
  append (by decide) (by decide) block_6641_6645 block_6645_6646

private theorem bound_6633_6646 : mass 6633 6646 ≤ 150670484 :=
  append (by decide) (by decide) block_6633_6641 bound_6641_6646

theorem cell_6441_6646 : mass 6441 6646 ≤ 3057435394 :=
  append (by decide) (by decide) bound_6441_6633 bound_6633_6646

private theorem block_6646_6774 : mass 6646 6774 ≤ 2238173049 :=
  certify 7 6646 0x340200c0201c0210c0200c02000020000200c02074020140200c020ac020440200c020140202c0200c0205c020000200c02000020d40200c0201c020140200c0202c020000200c020140201c0200c020000204c0200c02000020000200c02094020140200c02000020000200c02014020a40200c020000202c0200c020000201c0200c020ec020140200c02000020000200c02014020000200c020f40204402 2238173049 (by decide +kernel)

private theorem block_6774_6838 : mass 6774 6838 ≤ 1322266562 :=
  certify 6 6774 0xc02014020000200c02000020000200c020000204c0200c02044020140200c0201c0202c0200c02014020000200c020340201c0200c02000020000200c0202c020140200c02000020000200c0201402 1322266562 (by decide +kernel)

private theorem block_6838_6854 : mass 6838 6854 ≤ 146177460 :=
  certify 4 6838 0x1c020340200c020a4020140200c020000201c02 146177460 (by decide +kernel)

private theorem block_6854_6856 : mass 6854 6856 ≤ 0 :=
  certify 1 6854 0xc02 0 (by decide +kernel)

private theorem block_6856_6857 : mass 6856 6857 ≤ 0 :=
  certify 0 6856 0x2 0 (by decide +kernel)

private theorem bound_6646_6838 : mass 6646 6838 ≤ 3560439611 :=
  append (by decide) (by decide) block_6646_6774 block_6774_6838

private theorem bound_6854_6857 : mass 6854 6857 ≤ 0 :=
  append (by decide) (by decide) block_6854_6856 block_6856_6857

private theorem bound_6838_6857 : mass 6838 6857 ≤ 146177460 :=
  append (by decide) (by decide) block_6838_6854 bound_6854_6857

theorem cell_6646_6857 : mass 6646 6857 ≤ 3706617071 :=
  append (by decide) (by decide) bound_6646_6838 bound_6838_6857

private theorem block_6857_6985 : mass 6857 6985 ≤ 2455676168 :=
  certify 7 6857 0x80000803008070080000803008130080000803008000080500803008000080000803008050081100803008000080000803008350080b008030080700805008030081d0080d008030080500807008030080b00800008030081f0080000803008000080500803008430080000803008050083d008030085300847008030080000807008030080d00805008030080000800008030080500800008030081300800 2455676168 (by decide +kernel)

private theorem block_6985_7049 : mass 6985 7049 ≤ 1140217777 :=
  certify 6 6985 0x803008050080000803008000081f008030080d0084f008030080000805008030080700800008030080500800008030082b00807008030082f0080000803008000080500803008000081d0080300805 1140217777 (by decide +kernel)

private theorem block_7049_7065 : mass 7049 7065 ≤ 141703274 :=
  certify 4 7049 0x80700817008030080000805008030080b00807 141703274 (by decide +kernel)

private theorem block_7065_7073 : mass 7065 7073 ≤ 141462725 :=
  certify 3 7065 0x803008000082500803 141462725 (by decide +kernel)

private theorem block_7073_7075 : mass 7073 7075 ≤ 0 :=
  certify 1 7073 0x80b 0 (by decide +kernel)

private theorem bound_6857_7049 : mass 6857 7049 ≤ 3595893945 :=
  append (by decide) (by decide) block_6857_6985 block_6985_7049

private theorem bound_7065_7075 : mass 7065 7075 ≤ 141462725 :=
  append (by decide) (by decide) block_7065_7073 block_7073_7075

private theorem bound_7049_7075 : mass 7049 7075 ≤ 283165999 :=
  append (by decide) (by decide) block_7049_7065 bound_7065_7075

theorem cell_6857_7075 : mass 6857 7075 ≤ 3879059944 :=
  append (by decide) (by decide) bound_6857_7049 bound_7049_7075

private theorem block_7075_7203 : mass 7075 7203 ≤ 1540751618 :=
  certify 7 7075 0x81300817008030080500800008030080700800008030080b0082b00803008000080500803008470084300803008050080d00803008000081100803008170080000803008070080500803008250080b008030080500807008030080000800008030081100800008030080b00805008030080d00800008030080500800008030081f0082f0080300829008070080300813008050080300849008000080300805 1540751618 (by decide +kernel)

private theorem block_7203_7267 : mass 7203 7267 ≤ 1245029904 :=
  certify 6 7203 0x805008030083500807008030080500800008030080b0080000803008000080d00803008000080500803008070080000803008050081f00803008000080700803008000080000803008000080500803 1245029904 (by decide +kernel)

private theorem block_7267_7299 : mass 7267 7299 ≤ 274348677 :=
  certify 5 7267 0x80000805008030081700825008030080500800008030081d0081300803008070080b008030080d 274348677 (by decide +kernel)

private theorem block_7299_7300 : mass 7299 7300 ≤ 0 :=
  certify 0 7299 0x3 0 (by decide +kernel)

private theorem bound_7075_7267 : mass 7075 7267 ≤ 2785781522 :=
  append (by decide) (by decide) block_7075_7203 block_7203_7267

private theorem bound_7267_7300 : mass 7267 7300 ≤ 274348677 :=
  append (by decide) (by decide) block_7267_7299 block_7299_7300

theorem cell_7075_7300 : mass 7075 7300 ≤ 3060130199 :=
  append (by decide) (by decide) bound_7075_7267 bound_7267_7300

private theorem block_7300_7428 : mass 7300 7428 ≤ 1495878450 :=
  certify 7 7300 0x1c0200c02034020a40200c02000020140200c020000207c0200c020140202c0200c0201c020340200c020000204c0200c0214c020140200c0202c020bc0200c02014021240200c02000020d40200c02094020440200c0201c020140200c02000020000200c020140201c0200c020a40202c0200c02000020000200c02044020140200c02000020340200c020140211c0200c02000020000200c0210c0201c02 1495878450 (by decide +kernel)

private theorem block_7428_7492 : mass 7428 7492 ≤ 1071423243 :=
  certify 6 7428 0xc02000020000200c0201c020000200c02000020140200c0207c0201c0200c02014020440200c02000020000200c02074020000200c0202c020140200c0201c020ac0200c02014020000200c0204402 1071423243 (by decide +kernel)

private theorem block_7492_7524 : mass 7492 7524 ≤ 532517609 :=
  certify 5 7492 0x200c02124020000200c0202c0201c0200c02000020140200c02034020000200c02014020ec02 532517609 (by decide +kernel)

private theorem block_7524_7532 : mass 7524 7532 ≤ 132819764 :=
  certify 3 7524 0x44020000200c0201402 132819764 (by decide +kernel)

private theorem bound_7300_7492 : mass 7300 7492 ≤ 2567301693 :=
  append (by decide) (by decide) block_7300_7428 block_7428_7492

private theorem bound_7492_7532 : mass 7492 7532 ≤ 665337373 :=
  append (by decide) (by decide) block_7492_7524 block_7524_7532

theorem cell_7300_7532 : mass 7300 7532 ≤ 3232639066 :=
  append (by decide) (by decide) bound_7300_7492 bound_7492_7532

private theorem block_7532_7660 : mass 7532 7660 ≤ 2240896470 :=
  certify 7 7532 0xc02034020140200c0201c020000200c02014020000200c020000201c0200c02044020340200c02074020140200c020000204c0200c020140205c0200c0201c020000200c020000202c0200c0211c020140200c02000020000200c02014020000200c0202c020000200c020000210c0200c0201c020140200c02000020000200c020140201c0200c02000020000200c0204c020000200c02000020140200c02 2240896470 (by decide +kernel)

private theorem block_7660_7724 : mass 7660 7724 ≤ 1169799416 :=
  certify 6 7660 0x201c0200c02000020140200c0202c020340200c02014020000200c02000020ac0200c0201c020000200c02000020140200c020000201c0200c02014020000200c020000202c0200c0213c020bc02 1169799416 (by decide +kernel)

private theorem block_7724_7756 : mass 7724 7756 ≤ 387580940 :=
  certify 5 7724 0xc020000205c0200c020f4020140200c020000211c0200c020140202c0200c020ec020000200c02 387580940 (by decide +kernel)

private theorem block_7756_7764 : mass 7756 7764 ≤ 257798406 :=
  certify 3 7756 0x1c0200c020000200002 257798406 (by decide +kernel)

private theorem block_7764_7768 : mass 7764 7768 ≤ 0 :=
  certify 2 7764 0xc0201402 0 (by decide +kernel)

private theorem block_7768_7770 : mass 7768 7770 ≤ 0 :=
  certify 1 7768 0x4402 0 (by decide +kernel)

private theorem block_7770_7771 : mass 7770 7771 ≤ 0 :=
  certify 0 7770 0x2 0 (by decide +kernel)

private theorem bound_7660_7756 : mass 7660 7756 ≤ 1557380356 :=
  append (by decide) (by decide) block_7660_7724 block_7724_7756

private theorem bound_7532_7756 : mass 7532 7756 ≤ 3798276826 :=
  append (by decide) (by decide) block_7532_7660 bound_7660_7756

private theorem bound_7756_7768 : mass 7756 7768 ≤ 257798406 :=
  append (by decide) (by decide) block_7756_7764 block_7764_7768

private theorem bound_7768_7771 : mass 7768 7771 ≤ 0 :=
  append (by decide) (by decide) block_7768_7770 block_7770_7771

private theorem bound_7756_7771 : mass 7756 7771 ≤ 257798406 :=
  append (by decide) (by decide) bound_7756_7768 bound_7768_7771

theorem cell_7532_7771 : mass 7532 7771 ≤ 4056075232 :=
  append (by decide) (by decide) bound_7532_7756 bound_7756_7771

private theorem block_7771_7899 : mass 7771 7899 ≤ 1529922296 :=
  certify 7 7771 0x83500805008030080d0080700803008050080000803008000080000803008000081100803008000080500803008070081d008030080500800008030082f00807008030080b00800008030081100805008030082900800008030080500800008030080700800008030080d00849008030082500805008030081d0080b00803008050080000803008000080d008030082b0081f0080300807008050080300813 1529922296 (by decide +kernel)

private theorem block_7899_7931 : mass 7899 7931 ≤ 505466176 :=
  certify 5 7899 0x8030080000805008030085900800008030080500829008030080b0080000803008070080000803 505466176 (by decide +kernel)

private theorem block_7931_7935 : mass 7931 7935 ≤ 126055717 :=
  certify 2 7931 0x80000807 126055717 (by decide +kernel)

private theorem block_7935_7936 : mass 7935 7936 ≤ 0 :=
  certify 0 7935 0x3 0 (by decide +kernel)

private theorem bound_7771_7931 : mass 7771 7931 ≤ 2035388472 :=
  append (by decide) (by decide) block_7771_7899 block_7899_7931

private theorem bound_7931_7936 : mass 7931 7936 ≤ 126055717 :=
  append (by decide) (by decide) block_7931_7935 block_7935_7936

theorem cell_7771_7936 : mass 7771 7936 ≤ 2161444189 :=
  append (by decide) (by decide) bound_7771_7931 bound_7931_7936

private theorem block_7936_8000 : mass 7936 8000 ≤ 628254804 :=
  certify 6 7936 0x4c0202c0200c02000020f40200c0201c020140200c0205c0213c0200c020140201c0200c020340207c0200c020000204c0200c02124020140200c02000020000200c02014020340200c020440200002 628254804 (by decide +kernel)

private theorem block_8000_8016 : mass 8000 8016 ≤ 249687896 :=
  certify 4 8000 0x140200c02000020000200c02014020d40200c02 249687896 (by decide +kernel)

private theorem block_8016_8018 : mass 8016 8018 ≤ 124734939 :=
  certify 1 8016 0x2 124734939 (by decide +kernel)

private theorem bound_8000_8018 : mass 8000 8018 ≤ 374422835 :=
  append (by decide) (by decide) block_8000_8016 block_8016_8018

theorem cell_7936_8018 : mass 7936 8018 ≤ 1002677639 :=
  append (by decide) (by decide) block_7936_8000 bound_8000_8018

private theorem block_8018_8146 : mass 8018 8146 ≤ 1484213805 :=
  certify 7 8018 0xc020440201c0200c0213c020140200c020bc0202c0200c02014020000200c0205c020000200c0201c020000200c0202c020140200c020000201c0200c02014020000200c02000020000200c020ec020000200c020a4020140200c0201c020000200c020140202c0200c020000201c0200c020000214c0200c02034020140200c0202c020000200c02014020740200c0201c0205c0200c0211c020340200c02 1484213805 (by decide +kernel)

private theorem block_8146_8210 : mass 8146 8210 ≤ 856273667 :=
  certify 6 8146 0x20740200c02034020ec0200c0201c020140200c020000204c0200c020140201c0200c02000020340200c0202c020000200c02000020140200c02000020a40200c020140207c0200c020740200002 856273667 (by decide +kernel)

private theorem block_8210_8242 : mass 8210 8242 ≤ 607666760 :=
  certify 5 8210 0xc0201c020000200c02000020000200c0204c020140200c02000020000200c02014020ac0200c02 607666760 (by decide +kernel)

private theorem block_8242_8246 : mass 8242 8246 ≤ 121315056 :=
  certify 2 8242 0x140200002 121315056 (by decide +kernel)

private theorem block_8246_8248 : mass 8246 8248 ≤ 0 :=
  certify 1 8246 0xc02 0 (by decide +kernel)

private theorem bound_8018_8210 : mass 8018 8210 ≤ 2340487472 :=
  append (by decide) (by decide) block_8018_8146 block_8146_8210

private theorem bound_8242_8248 : mass 8242 8248 ≤ 121315056 :=
  append (by decide) (by decide) block_8242_8246 block_8246_8248

private theorem bound_8210_8248 : mass 8210 8248 ≤ 728981816 :=
  append (by decide) (by decide) block_8210_8242 bound_8242_8248

theorem cell_8018_8248 : mass 8018 8248 ≤ 3069469288 :=
  append (by decide) (by decide) bound_8018_8210 bound_8210_8248

private theorem block_8248_8264 : mass 8248 8264 ≤ 121021421 :=
  certify 4 8248 0x202c0200c0205c020140200c020940212402 121021421 (by decide +kernel)

private theorem block_8264_8272 : mass 8264 8272 ≤ 120933608 :=
  certify 3 8264 0xc020000201c0200c02 120933608 (by decide +kernel)

private theorem block_8272_8273 : mass 8272 8273 ≤ 0 :=
  certify 0 8272 0x2 0 (by decide +kernel)

private theorem bound_8264_8273 : mass 8264 8273 ≤ 120933608 :=
  append (by decide) (by decide) block_8264_8272 block_8272_8273

theorem cell_8248_8273 : mass 8248 8273 ≤ 241955029 :=
  append (by decide) (by decide) block_8248_8264 bound_8264_8273

private theorem block_8273_8529 : mass 8273 8529 ≤ 3098082347 :=
  certify 8 8273 0x8000080500803008000080700803008050080000803008430082f008030080b00800008030081d0080500803008070080d008030080500811008030083d0080700803008250082b00803008000080500803008000080b00803008050084f008030080700800008030080000817008030080b00805008030080000800008030080500800008030080000813008030082f0080d008030080700805008030081f00825008030080500807008030080000800008030085300811008030080000805008030080b00800008030080500800008030080d0083d00803008000080700803008110080500803008130081f00803008050080d00803008000080b008030080700835008030080000805008030080000807008030080500813008030082b00800008030080000800008030080000805008030080700811008030080500800 3098082347 (by decide +kernel)

private theorem block_8529_8533 : mass 8529 8533 ≤ 0 :=
  certify 2 8529 0x81300803 0 (by decide +kernel)

private theorem block_8533_8535 : mass 8533 8535 ≤ 0 :=
  certify 1 8533 0x807 0 (by decide +kernel)

private theorem bound_8529_8535 : mass 8529 8535 ≤ 0 :=
  append (by decide) (by decide) block_8529_8533 block_8533_8535

theorem cell_8273_8535 : mass 8273 8535 ≤ 3098082347 :=
  append (by decide) (by decide) block_8273_8529 bound_8529_8535

private theorem block_8535_8791 : mass 8535 8791 ≤ 3693673766 :=
  certify 8 8535 0x80b008030080500800008030080000843008030081f00807008030080b00805008030080000813008030080500800008030080d0080000803008070080000803008000080500803008000080700803008050080b00803008000081700803008000081f008030080000805008030080700800008030080500800008030080000807008030081300800008030080000805008030080d0080000803008050080000803008070080b008030081100829008030080000805008030080000835008030080500859008030080000800008030080000825008030080700805008030084f00800008030080500807008030080000800008030080d0080b008030081f00805008030080000817008030080500800008030080b0080d008030080000807008030082b0080500803008110085300803008050080000803008000080000803 3693673766 (by decide +kernel)

private theorem block_8791_8807 : mass 8791 8807 ≤ 113597638 :=
  certify 4 8791 0x803008000080d008030081300805008030083b 113597638 (by decide +kernel)

theorem cell_8535_8807 : mass 8535 8807 ≤ 3807271404 :=
  append (by decide) (by decide) block_8535_8791 block_8791_8807

private theorem block_8807_9063 : mass 8807 9063 ≤ 3358398255 :=
  certify 8 8807 0x80d0080000803008050080b008030080000853008030080000800008030080700805008030080b00800008030080500807008030081d0084700803008000080000803008000080500803008000080000803008050081100803008590080b008030080d00807008030082f0080500803008000080000803008050080000803008110080d00803008070080000803008170080500803008000080700803008050080000803008000084f00803008000080b00803008250080500803008070083b00803008050081d008030080b0080700803008000081100803008000080500803008530080d008030080500813008030080700800008030080000800008030081100805008030083500800008030080500825008030080000800008030080b00800008030080700805008030080000800008030080500807008030081700800 3358398255 (by decide +kernel)

private theorem block_9063_9079 : mass 9063 9079 ≤ 110290063 :=
  certify 4 9063 0x81d008030082b0082f00803008000080500803 110290063 (by decide +kernel)

private theorem block_9079_9087 : mass 9079 9087 ≤ 0 :=
  certify 3 9079 0x8050081f0080300807 0 (by decide +kernel)

private theorem bound_9063_9087 : mass 9063 9087 ≤ 110290063 :=
  append (by decide) (by decide) block_9063_9079 block_9079_9087

theorem cell_8807_9087 : mass 8807 9087 ≤ 3468688318 :=
  append (by decide) (by decide) block_8807_9063 bound_9063_9087

private theorem block_9087_9343 : mass 9087 9343 ≤ 3146821662 :=
  certify 8 9087 0x80000803008000080500803008070081300803008050080000803008000080700803008430080000803008290080500803008470081100803008050080000803008070082500803008000080000803008000080500803008490080d00803008050083b008030082f0080000803008130080b008030080700805008030080000800008030080500807008030080b00800008030081700800008030080d00805008030083d00800008030080500800008030080000811008030081d00807008030080000805008030080000843008030080500800008030083500859008030080700800008030080000805008030080000807008030080500829008030080d0080000803008000081700803008000080500803008070080b00803008050080d008030080000807008030080000813008030080b0080500803008000083d00803 3146821662 (by decide +kernel)

private theorem block_9343_9375 : mass 9343 9375 ≤ 320707513 :=
  certify 5 9343 0x80700800008030081100805008030080b0080700803008050082f00803008000080d0080300800 320707513 (by decide +kernel)

theorem cell_9087_9375 : mass 9087 9375 ≤ 3467529175 :=
  append (by decide) (by decide) block_9087_9343 block_9343_9375

private theorem block_9375_9631 : mass 9375 9631 ≤ 3160690428 :=
  certify 8 9375 0x80000803008050080000803008000083b008030080000807008030080d0080500803008000081d008030080500835008030082b0080000803008070080b008030083d00805008030081100807008030080500849008030080b00813008030082900800008030080000805008030080700800008030080500800008030080d00807008030085900800008030081f0080500803008000082500803008050080d008030080700800008030080b00800008030083500805008030081300800008030080500800008030081100800008030080000800008030080700805008030080d0080b008030080500807008030080000800008030080000800008030080b0080500803008000080000803008050080000803008610081700803008000080700803008000080500803008000082900803008050080b00803008530080000803 3160690428 (by decide +kernel)

private theorem block_9631_9663 : mass 9631 9663 ≤ 414680183 :=
  certify 5 9631 0x8000080d00803008050080700803008000080b00803008000081f0080300817008050080300800 414680183 (by decide +kernel)

private theorem block_9663_9671 : mass 9663 9671 ≤ 0 :=
  certify 3 9663 0x803008070080500803 0 (by decide +kernel)

private theorem block_9671_9673 : mass 9671 9673 ≤ 0 :=
  certify 1 9671 0x813 0 (by decide +kernel)

private theorem bound_9375_9663 : mass 9375 9663 ≤ 3575370611 :=
  append (by decide) (by decide) block_9375_9631 block_9631_9663

private theorem bound_9663_9673 : mass 9663 9673 ≤ 0 :=
  append (by decide) (by decide) block_9663_9671 block_9671_9673

theorem cell_9375_9673 : mass 9375 9673 ≤ 3575370611 :=
  append (by decide) (by decide) bound_9375_9663 bound_9663_9673

private theorem block_9673_9929 : mass 9673 9929 ≤ 3062302171 :=
  certify 8 9673 0x803008050080000803008070082f00803008170080b00803008000080500803008000081300803008050080d008030080b00800008030080000829008030080700805008030080000847008030080500807008030080000800008030083b00800008030082b00805008030080d0080000803008050080000803008000081f008030080b0080700803008000080500803008000081100803008050080000803008290086100803008070080000803008000080500803008000080700803008050081d008030080000800008030080d0082b008030080b0080500803008070080000803008050080000803008000080700803008000082500803008470080500803008000080000803008050080b008030080700811008030081f00859008030080000805008030080b008000080300805008170080300800008000080300811 3062302171 (by decide +kernel)

private theorem block_9929_9961 : mass 9929 9961 ≤ 402515990 :=
  certify 5 9929 0x817008030080500825008030080000807008030083d00800008030081300805008030080000800 402515990 (by decide +kernel)

private theorem block_9961_9977 : mass 9961 9977 ≤ 200601824 :=
  certify 4 9961 0x803008000080d0080300800008050080300807 200601824 (by decide +kernel)

private theorem block_9977_9981 : mass 9977 9981 ≤ 0 :=
  certify 2 9977 0x8110080b 0 (by decide +kernel)

private theorem bound_9673_9961 : mass 9673 9961 ≤ 3464818161 :=
  append (by decide) (by decide) block_9673_9929 block_9929_9961

private theorem bound_9961_9981 : mass 9961 9981 ≤ 200601824 :=
  append (by decide) (by decide) block_9961_9977 block_9977_9981

theorem cell_9673_9981 : mass 9673 9981 ≤ 3665419985 :=
  append (by decide) (by decide) bound_9673_9961 bound_9961_9981

private theorem block_9981_10237 : mass 9981 10237 ≤ 2471370712 :=
  certify 8 9981 0x805008030080d00835008030080500800008030080b00811008030080700800008030083b0080500803008650080700803008050080000803008170083d008030081100800008030080000805008030080700800008030080500800008030080000807008030080b0080000803008490080500803008000080000803008050080000803008070080d00803008350081d00803008430080500803008000080b008030080500800008030080000817008030080000800008030080700805008030081100800008030080500807008030080000800008030081d0080000803008590080500803008130080d00803008050080b008030080000800008030084f00807008030082500805008030080b0082b008030080500811008030080000800008030080700849008030080d0080500803008610080700803008050084300803 2471370712 (by decide +kernel)

private theorem block_10237_10269 : mass 10237 10269 ≤ 487624442 :=
  certify 5 10237 0x80000805008030081f00800008030080500800008030082500800008030080000807008030081d 487624442 (by decide +kernel)

private theorem block_10269_10285 : mass 10269 10285 ≤ 194704053 :=
  certify 4 10269 0x80700803008130082b00803008000080000803 194704053 (by decide +kernel)

private theorem block_10285_10293 : mass 10285 10293 ≤ 97191176 :=
  certify 3 10285 0x829008000080300805 97191176 (by decide +kernel)

private theorem block_10293_10297 : mass 10293 10297 ≤ 0 :=
  certify 2 10293 0x80500803 0 (by decide +kernel)

private theorem block_10297_10298 : mass 10297 10298 ≤ 0 :=
  certify 0 10297 0x7 0 (by decide +kernel)

private theorem bound_10237_10285 : mass 10237 10285 ≤ 682328495 :=
  append (by decide) (by decide) block_10237_10269 block_10269_10285

private theorem bound_9981_10285 : mass 9981 10285 ≤ 3153699207 :=
  append (by decide) (by decide) block_9981_10237 bound_10237_10285

private theorem bound_10293_10298 : mass 10293 10298 ≤ 0 :=
  append (by decide) (by decide) block_10293_10297 block_10297_10298

private theorem bound_10285_10298 : mass 10285 10298 ≤ 97191176 :=
  append (by decide) (by decide) block_10285_10293 bound_10293_10298

theorem cell_9981_10298 : mass 9981 10298 ≤ 3250890383 :=
  append (by decide) (by decide) bound_9981_10285 bound_10285_10298

private theorem block_10298_10554 : mass 10298 10554 ≤ 2496840244 :=
  certify 8 10298 0xf40200c0201c020d40200c020340214c0200c020a4020140200c02000020000200c02014020440200c0210c020340200c020000205c0200c0201c020140200c02000020000200c020140201c0200c02044020000200c0202c020bc0200c02000020140200c020940204c0200c02014020000200c02000020000200c020000201c0200c0207c020140200c020d40202c0200c02014020000200c02000020000200c0201c020440200c0202c020140200c020740201c0200c02014021940200c02000020940200c0204c020000200c02034020140200c0201c021840200c020140202c0200c020000201c0200c020ac020340200c02000020140200c0202c0213c0200c02014020000200c0201c020000200c02000020000200c0205c020140200c02000020440200c02014020000200c020340202c0200c02000020000200c02 2496840244 (by decide +kernel)

private theorem block_10554_10618 : mass 10554 10618 ≤ 660976287 :=
  certify 6 10554 0xc02014020000200c0219c020000200c0205c020000200c02000020140200c0201c020000200c020140204c0200c0211c0201c0200c021840202c0200c02000020140200c020ec020000200c0201402 660976287 (by decide +kernel)

private theorem block_10618_10622 : mass 10618 10622 ≤ 0 :=
  certify 2 10618 0x340201c02 0 (by decide +kernel)

private theorem block_10622_10624 : mass 10622 10624 ≤ 0 :=
  certify 1 10622 0xc02 0 (by decide +kernel)

private theorem block_10624_10625 : mass 10624 10625 ≤ 0 :=
  certify 0 10624 0x2 0 (by decide +kernel)

private theorem bound_10298_10618 : mass 10298 10618 ≤ 3157816531 :=
  append (by decide) (by decide) block_10298_10554 block_10554_10618

private theorem bound_10622_10625 : mass 10622 10625 ≤ 0 :=
  append (by decide) (by decide) block_10622_10624 block_10624_10625

private theorem bound_10618_10625 : mass 10618 10625 ≤ 0 :=
  append (by decide) (by decide) block_10618_10622 bound_10622_10625

theorem cell_10298_10625 : mass 10298 10625 ≤ 3157816531 :=
  append (by decide) (by decide) bound_10298_10618 bound_10618_10625

private theorem block_10625_10881 : mass 10625 10881 ≤ 2513014846 :=
  certify 8 10625 0x80b0084900803008530080700803008000080500803008000080000803008050080000803008130080000803008070082500803008000080500803008000080700803008050084f008030081f0081d008030080b0081300803008650080500803008070080000803008050082b008030080000807008030082900800008030080d0080500803008000080b00803008050082f00803008070081f00803008000080d008030080b00805008030081700800008030080500800008030080000811008030080000847008030080700805008030080000800008030080500807008030080d00813008030081100800008030080000805008030080b0083b00803008050080d008030082f0080000803008000080700803008000080500803008000081700803008050081d00803008000080b008030080700800008030080000805 2513014846 (by decide +kernel)

private theorem block_10881_10945 : mass 10881 10945 ≤ 641775255 :=
  certify 6 10881 0x81f008030080000800008030080d0081100803008070080500803008430083d00803008050080700803008000080d00803008000080b00803008110080500803008000080000803008050080000803 641775255 (by decide +kernel)

private theorem block_10945_10961 : mass 10945 10961 ≤ 182598400 :=
  certify 4 10945 0x8030080000805008030082f008000080300805 182598400 (by decide +kernel)

private theorem block_10961_10963 : mass 10961 10963 ≤ 0 :=
  certify 1 10961 0x861 0 (by decide +kernel)

private theorem bound_10625_10945 : mass 10625 10945 ≤ 3154790101 :=
  append (by decide) (by decide) block_10625_10881 block_10881_10945

private theorem bound_10945_10963 : mass 10945 10963 ≤ 182598400 :=
  append (by decide) (by decide) block_10945_10961 block_10961_10963

theorem cell_10625_10963 : mass 10625 10963 ≤ 3337388501 :=
  append (by decide) (by decide) bound_10625_10945 bound_10945_10963

private theorem block_10963_11219 : mass 10963 11219 ≤ 2343994703 :=
  certify 8 10963 0x8030080500800008030080b00807008030081100817008030080000805008030081300843008030080500835008030080700800008030080000800008030080d00805008030080000800008030080500813008030080000847008030080b0080d00803008070080500803008000081f008030080500807008030080000800008030080000829008030081d0080500803008110080b008030080500800008030080d00800008030080000807008030080b0080500803008000080000803008050080d00803008000080000803008070082b008030080000805008030083d0080700803008050080b00803008290080000803008490086700803008170080500803008070086500803008050080000803008110080700803008000081d008030080000805008030084f0080000803008050080000803008070080b0080300813 2343994703 (by decide +kernel)

private theorem block_11219_11283 : mass 11219 11283 ≤ 621804660 :=
  certify 6 11219 0x81d00800008030080500800008030083b00813008030080700800008030080000805008030080000807008030080500800008030080000811008030082f0080b00803008670080500803008070080d 621804660 (by decide +kernel)

private theorem block_11283_11299 : mass 11283 11299 ≤ 88597502 :=
  certify 4 11283 0x80b00803008170080700803008000080500803 88597502 (by decide +kernel)

private theorem block_11299_11307 : mass 11299 11307 ≤ 88503408 :=
  certify 3 11299 0x805008590080300800 88503408 (by decide +kernel)

private theorem block_11307_11311 : mass 11307 11311 ≤ 0 :=
  certify 2 11307 0x82b00803 0 (by decide +kernel)

private theorem bound_10963_11283 : mass 10963 11283 ≤ 2965799363 :=
  append (by decide) (by decide) block_10963_11219 block_11219_11283

private theorem bound_11299_11311 : mass 11299 11311 ≤ 88503408 :=
  append (by decide) (by decide) block_11299_11307 block_11307_11311

private theorem bound_11283_11311 : mass 11283 11311 ≤ 177100910 :=
  append (by decide) (by decide) block_11283_11299 bound_11299_11311

theorem cell_10963_11311 : mass 10963 11311 ≤ 3142900273 :=
  append (by decide) (by decide) bound_10963_11283 bound_11283_11311

private theorem block_11311_11567 : mass 11311 11567 ≤ 2274395701 :=
  certify 8 11311 0x8030081f0080b008030080700805008030080000800008030080500807008030080b0085300803008130080d00803008000080500803008290080000803008050081d008030081100825008030080000807008030080000805008030080000800008030080500800008030080d0081700803008070080000803008000080500803008490080700803008050080d008030086b0080000803008000081100803008000080500803008070080b008030080500800008030081300807008030086500800008030080b00805008030080d0080000803008050080000803008070083b008030080000813008030081f0080500803008530080000803008050080b008030082500829008030080000800008030080700805008030080b0081100803008050080700803008000082f008030080d008000080300800008050080300800 2274395701 (by decide +kernel)

private theorem block_11567_11631 : mass 11567 11631 ≤ 517286868 :=
  certify 6 11567 0x81d00807008030083b0080000803008000080500803008110080d00803008050082900803008070080000803008000084300803008000080500803008250080000803008050084700803008170082b 517286868 (by decide +kernel)

private theorem block_11631_11663 : mass 11631 11663 ≤ 171747715 :=
  certify 5 11631 0x8030085900800008030082b0083d00803008130080500803008070086700803008050080000803 171747715 (by decide +kernel)

private theorem block_11663_11671 : mass 11663 11671 ≤ 0 :=
  certify 3 11663 0x80700803008050086b 0 (by decide +kernel)

private theorem bound_11311_11631 : mass 11311 11631 ≤ 2791682569 :=
  append (by decide) (by decide) block_11311_11567 block_11567_11631

private theorem bound_11631_11671 : mass 11631 11671 ≤ 171747715 :=
  append (by decide) (by decide) block_11631_11663 block_11663_11671

theorem cell_11311_11671 : mass 11311 11671 ≤ 2963430284 :=
  append (by decide) (by decide) bound_11311_11631 bound_11631_11671

private theorem block_11671_11927 : mass 11671 11927 ≤ 2373649368 :=
  certify 8 11671 0x8030080000807008030081100805008030082b0080000803008050080000803008490080000803008070080b008030080000805008030086d0080700803008050081f008030080b0080000803008000081d00803008470080500803008070081100803008050080d008030080000807008030080000800008030080000805008030080000835008030080500800008030080700800008030080b00800008030082f00805008030080d00800008030080500800008030080000800008030083d0084f00803008070080500803008130080b008030080500807008030081f0081100803008000083b008030080b00805008030080000825008030080500813008030080000800008030080d0080700803008170080500803008000080000803008050080b00803008000080d008030080700800008030080000805008030080b 2373649368 (by decide +kernel)

private theorem block_11927_11991 : mass 11927 11991 ≤ 836402410 :=
  certify 6 11927 0x8130080000803008170080000803008070080500803008000080000803008050080700803008000080b008030080000811008030080d00805008030080000800008030080500800008030084f00800 836402410 (by decide +kernel)

private theorem block_11991_12023 : mass 11991 12023 ≤ 166541766 :=
  certify 5 11991 0x803008070083d008030082900800008030080000805008030080b0080d00803008050084300803 166541766 (by decide +kernel)

private theorem block_12023_12039 : mass 12023 12039 ≤ 83077179 :=
  certify 4 12023 0x8000080500803008350081700803008050080b 83077179 (by decide +kernel)

private theorem block_12039_12041 : mass 12039 12041 ≤ 0 :=
  certify 1 12039 0x803 0 (by decide +kernel)

private theorem bound_11671_11991 : mass 11671 11991 ≤ 3210051778 :=
  append (by decide) (by decide) block_11671_11927 block_11927_11991

private theorem bound_12023_12041 : mass 12023 12041 ≤ 83077179 :=
  append (by decide) (by decide) block_12023_12039 block_12039_12041

private theorem bound_11991_12041 : mass 11991 12041 ≤ 249618945 :=
  append (by decide) (by decide) block_11991_12023 bound_12023_12041

theorem cell_11671_12041 : mass 11671 12041 ≤ 3459670723 :=
  append (by decide) (by decide) bound_11671_11991 bound_11991_12041

private theorem block_12041_12297 : mass 12041 12297 ≤ 2383230486 :=
  certify 8 12041 0x8050081300803008000080b008030084700800008030080000805008030080700800008030080500800008030080d0080700803008000080000803008250080500803008000080000803008050080d00803008070080000803008110080b00803008130080500803008000081d008030080500800008030080b00800008030085900849008030080700805008030080d00813008030080500807008030082b00817008030080000800008030080000805008030081d00800008030080500800008030083d00835008030080b00807008030084300805008030081100800008030080500800008030080000800008030080700800008030080000805008030086b0080700803008050082b008030082f0080d008030080000800008030080b0080500803008070081f008030080500811008030080000807008030080000800 2383230486 (by decide +kernel)

private theorem block_12297_12361 : mass 12297 12361 ≤ 405561770 :=
  certify 6 12297 0x81100803008050080b008030083500800008030080000807008030080d00805008030080b0080000803008050080000803008610086d00803008070080d008030081f0080500803008000080700803 405561770 (by decide +kernel)

private theorem block_12361_12393 : mass 12361 12393 ≤ 323101874 :=
  certify 5 12361 0x8000080d008030080500807008030080000800008030080000859008030085300805008030082f 323101874 (by decide +kernel)

private theorem block_12393_12409 : mass 12393 12409 ≤ 80638659 :=
  certify 4 12393 0x813008030084f0080000803008070080500803 80638659 (by decide +kernel)

private theorem block_12409_12417 : mass 12409 12417 ≤ 161147374 :=
  certify 3 12409 0x805008000080300800 161147374 (by decide +kernel)

private theorem block_12417_12421 : mass 12417 12421 ≤ 0 :=
  certify 2 12417 0x80b00803 0 (by decide +kernel)

private theorem block_12421_12423 : mass 12421 12423 ≤ 80508816 :=
  certify 1 12421 0x800 80508816 (by decide +kernel)

private theorem block_12423_12424 : mass 12423 12424 ≤ 0 :=
  certify 0 12423 0x3 0 (by decide +kernel)

private theorem bound_12041_12361 : mass 12041 12361 ≤ 2788792256 :=
  append (by decide) (by decide) block_12041_12297 block_12297_12361

private theorem bound_12361_12409 : mass 12361 12409 ≤ 403740533 :=
  append (by decide) (by decide) block_12361_12393 block_12393_12409

private theorem bound_12041_12409 : mass 12041 12409 ≤ 3192532789 :=
  append (by decide) (by decide) bound_12041_12361 bound_12361_12409

private theorem bound_12409_12421 : mass 12409 12421 ≤ 161147374 :=
  append (by decide) (by decide) block_12409_12417 block_12417_12421

private theorem bound_12421_12424 : mass 12421 12424 ≤ 80508816 :=
  append (by decide) (by decide) block_12421_12423 block_12423_12424

private theorem bound_12409_12424 : mass 12409 12424 ≤ 241656190 :=
  append (by decide) (by decide) bound_12409_12421 bound_12421_12424

theorem cell_12041_12424 : mass 12041 12424 ≤ 3434188979 :=
  append (by decide) (by decide) bound_12041_12409 bound_12409_12424

private theorem block_12424_12680 : mass 12424 12680 ≤ 2469796831 :=
  certify 8 12424 0x7c0201c0200c0204c020000200c020d4020140200c0202c020000200c02014020000200c0201c020000200c020bc020000200c02000020140200c02044021240200c02014020340200c020000202c0200c02000020000200c0201c020140200c02000020ac0200c020140201c0200c02000020a40200c020000205c0200c02000020140200c02034020000200c02014020440200c0204c020740200c020000201c0200c02000020140200c02000020000200c020140214c0200c0202c020000200c0201c0204c0200c02000020140200c020000201c0200c02014020000200c02074020000200c02034020000200c02000020140200c0201c020000200c02014020000200c020940201c0200c0202c020440200c02000020140200c02000020ec0200c020140205c0200c0201c020000200c020000207c0200c020440201402 2469796831 (by decide +kernel)

private theorem block_12680_12808 : mass 12680 12808 ≤ 941824145 :=
  certify 7 12680 0xc020140201c0200c020000210c0200c0202c020000200c0204c020140200c02000020340200c02014020d40200c021c4020440200c020000201c0200c02000020140200c020a40202c0200c02014020000200c02000020bc0200c0201c020740200c0202c020140200c020000201c0200c02014020000200c0211c021840200c02000020340200c02000020140200c0201c020000200c020140202c0200c02 941824145 (by decide +kernel)

private theorem block_12808_12816 : mass 12808 12816 ≤ 78070107 :=
  certify 3 12808 0x140200c0205c0200002 78070107 (by decide +kernel)

private theorem block_12816_12818 : mass 12816 12818 ≤ 0 :=
  certify 1 12816 0x1c02 0 (by decide +kernel)

private theorem block_12818_12819 : mass 12818 12819 ≤ 0 :=
  certify 0 12818 0x2 0 (by decide +kernel)

private theorem bound_12424_12808 : mass 12424 12808 ≤ 3411620976 :=
  append (by decide) (by decide) block_12424_12680 block_12680_12808

private theorem bound_12816_12819 : mass 12816 12819 ≤ 0 :=
  append (by decide) (by decide) block_12816_12818 block_12818_12819

private theorem bound_12808_12819 : mass 12808 12819 ≤ 78070107 :=
  append (by decide) (by decide) block_12808_12816 bound_12816_12819

theorem cell_12424_12819 : mass 12424 12819 ≤ 3489691083 :=
  append (by decide) (by decide) bound_12424_12808 bound_12808_12819

private theorem block_12819_13075 : mass 12819 13075 ≤ 2240194598 :=
  certify 8 12819 0x811008030080700849008030080000825008030080b00805008030081f00800008030080500800008030080d00800008030080000853008030080700805008030081d0082f008030080500807008030080000800008030080000800008030082900805008030080b0081f008030080500800008030080000813008030080000807008030080000805008030080d0080000803008050080000803008170080b008030080700800008030081100805008030084300807008030080500800008030080000800008030082500800008030080000805008030080700800008030080500800008030080000807008030080d0080b008030084f00805008030083d0081100803008050081300803008070080d008030080000847008030081d0080500803008000082500803008050082900803008000086500803008000080000803 2240194598 (by decide +kernel)

private theorem block_13075_13203 : mass 13075 13203 ≤ 1065281523 :=
  certify 7 13075 0x82b0084300803008050084f008030080b0080000803008000080700803008000080500803008000080d00803008050080000803008000083b008030080700800008030080000805008030081100807008030080500817008030081300800008030080b00800008030080d0080500803008070080000803008050080000803008000080700803008000080d00803008170080500803008670080b0080300805 1065281523 (by decide +kernel)

private theorem block_13203_13219 : mass 13203 13219 ≤ 75660135 :=
  certify 4 13203 0x80000803008490080b008030082f0080500803 75660135 (by decide +kernel)

private theorem block_13219_13223 : mass 13219 13223 ≤ 75648688 :=
  certify 2 13219 0x80300800 75648688 (by decide +kernel)

private theorem block_13223_13225 : mass 13223 13225 ≤ 0 :=
  certify 1 13223 0x807 0 (by decide +kernel)

private theorem block_13225_13226 : mass 13225 13226 ≤ 0 :=
  certify 0 13225 0x5 0 (by decide +kernel)

private theorem bound_13075_13219 : mass 13075 13219 ≤ 1140941658 :=
  append (by decide) (by decide) block_13075_13203 block_13203_13219

private theorem bound_12819_13219 : mass 12819 13219 ≤ 3381136256 :=
  append (by decide) (by decide) block_12819_13075 bound_13075_13219

private theorem bound_13223_13226 : mass 13223 13226 ≤ 0 :=
  append (by decide) (by decide) block_13223_13225 block_13225_13226

private theorem bound_13219_13226 : mass 13219 13226 ≤ 75648688 :=
  append (by decide) (by decide) block_13219_13223 bound_13223_13226

theorem cell_12819_13226 : mass 12819 13226 ≤ 3456784944 :=
  append (by decide) (by decide) bound_12819_13219 bound_13219_13226

private theorem block_13226_13482 : mass 13226 13482 ≤ 1946283762 :=
  certify 8 13226 0x340200c02000020140200c0204c020000200c02014020000200c020ac020000200c0202c020000200c0201c020140200c02000021640200c020140201c0200c02034020740200c0207c020000200c02000020140200c020000202c0200c02014020340200c02000020000200c020ec0201c0200c0202c020140200c02000020440200c02014020ac0200c02074020000200c0201c0207c0200c0204c020140200c020340201c0200c020140202c0200c02000020000200c0210c020000200c02000020140200c0201c0204c0200c02014020000200c020000201c0200c020d4020bc0200c02000020140200c02000021840200c02014020940200c0201c0202c0200c020340205c0200c02000020140200c02164020000200c02014020740200c02000020340200c02044020000200c0201c020140200c02194020000200c02 1946283762 (by decide +kernel)

private theorem block_13482_13610 : mass 13482 13610 ≤ 738317929 :=
  certify 7 13482 0x7c0202c0200c020f40201c0200c02000020140200c02000021ac0200c02014020440200c02094020000200c0201c020a40200c02000020140200c0211c0201c0200c02014020000200c020440204c0200c020740202c0200c02000020140200c0201c0214c0200c02014020000200c0202c0201c0200c02000020ec0200c02034020140200c0205c020000200c020140219c0200c0201c020000200c0218402 738317929 (by decide +kernel)

private theorem block_13610_13642 : mass 13610 13642 ≤ 293621176 :=
  certify 5 13610 0xc0205c020340200c02000020ac0200c02000020140200c020d4020000200c02014020000200c02 293621176 (by decide +kernel)

private theorem block_13642_13646 : mass 13642 13646 ≤ 0 :=
  certify 2 13642 0x140201c02 0 (by decide +kernel)

private theorem block_13646_13647 : mass 13646 13647 ≤ 0 :=
  certify 0 13646 0x2 0 (by decide +kernel)

private theorem bound_13226_13610 : mass 13226 13610 ≤ 2684601691 :=
  append (by decide) (by decide) block_13226_13482 block_13482_13610

private theorem bound_13642_13647 : mass 13642 13647 ≤ 0 :=
  append (by decide) (by decide) block_13642_13646 block_13646_13647

private theorem bound_13610_13647 : mass 13610 13647 ≤ 293621176 :=
  append (by decide) (by decide) block_13610_13642 bound_13642_13647

theorem cell_13226_13647 : mass 13226 13647 ≤ 2978222867 :=
  append (by decide) (by decide) bound_13226_13610 bound_13610_13647

private theorem block_13647_13903 : mass 13647 13903 ≤ 2179145373 :=
  certify 8 13647 0x800008030080d00805008030081d0081100803008050080000803008000080000803008000080b008030080700805008030085300800008030080500807008030080b0083d008030086d00800008030086500805008030080000800008030080500817008030080d0082900803008130080700803008000080500803008250080000803008050080d008030080000811008030080700800008030081700805008030082f00807008030080500800008030080000800008030081100800008030083b0080500803008070080b00803008050081f008030080000807008030080000800008030080b0080500803008000080000803008050084700803008070080000803008000080000803008000080500803008000080000803008050080b00803008000084f008030080d00813008030080700805008030080b0080000803 2179145373 (by decide +kernel)

private theorem block_13903_14031 : mass 13903 14031 ≤ 931225547 :=
  certify 7 13903 0x8000080d008030082500807008030086b0080500803008000080000803008050080b008030080000800008030080700811008030084700805008030080b00807008030080500859008030083d0080000803008000081700803008110080500803008070080d00803008050084900803008350080700803008000080000803008130080500803008000081f0080300805008000080300807008000080300800 931225547 (by decide +kernel)

private theorem block_14031_14063 : mass 14031 14063 ≤ 213568848 :=
  certify 5 14031 0x8030081100800008030080d00800008030080b0080500803008130086500803008050080000803 213568848 (by decide +kernel)

private theorem block_14063_14079 : mass 14063 14079 ≤ 71068155 :=
  certify 4 14063 0x8070080500803008000080b008030080500807 71068155 (by decide +kernel)

private theorem block_14079_14080 : mass 14079 14080 ≤ 0 :=
  certify 0 14079 0x3 0 (by decide +kernel)

private theorem bound_13647_14031 : mass 13647 14031 ≤ 3110370920 :=
  append (by decide) (by decide) block_13647_13903 block_13903_14031

private theorem bound_14063_14080 : mass 14063 14080 ≤ 71068155 :=
  append (by decide) (by decide) block_14063_14079 block_14079_14080

private theorem bound_14031_14080 : mass 14031 14080 ≤ 284637003 :=
  append (by decide) (by decide) block_14031_14063 bound_14063_14080

theorem cell_13647_14080 : mass 13647 14080 ≤ 3395007923 :=
  append (by decide) (by decide) bound_13647_14031 bound_14031_14080

private theorem block_14080_14336 : mass 14080 14336 ≤ 1548709595 :=
  certify 8 14080 0x140202c0200c0201c020000200c02000020000200c0219c020140200c0202c020a40200c02014020000200c0213c020440200c020000207c0200c0201c020140200c02000021b40200c020140201c0200c0204c0202c0200c02044020340200c020d4020140200c02000020000200c02014020000200c020740205c0200c020ac0201c0200c020a4020140200c02000020ec0200c02014020f40200c02034020000200c0201c0202c0200c02000020140200c0205c0201c0200c02014020340200c0202c020000200c02000020940200c0207c020140200c0201c020000200c02014020000200c020000201c0200c020000213c0200c0210c020140200c020340211c0200c02014020740200c0201c0204c0200c0202c0219c0200c02000020140200c020ec0205c0200c02014020440200c02124020000200c020000200002 1548709595 (by decide +kernel)

private theorem block_14336_14464 : mass 14336 14464 ≤ 1041099241 :=
  certify 7 14336 0xc020000204c0200c02014021840200c02000020000200c0202c0201c0200c02000020140200c02000020bc0200c02014020000200c02000020340200c0201c020000200c02000020140200c020000201c0200c02014020940200c02000020000200c0204c021240200c0202c020140200c0201c020000200c02014020d40200c0214c0201c0200c0207c021c40200c02000020140200c02000020340200c02 1041099241 (by decide +kernel)

private theorem block_14464_14528 : mass 14464 14528 ≤ 275909939 :=
  certify 6 14464 0x124020140200c02034020000200c020140205c0200c0202c021640200c02000020440200c0201c020140200c020ac020000200c020140201c0200c020000207c0200c020a4020740200c020440201402 275909939 (by decide +kernel)

private theorem bound_14336_14528 : mass 14336 14528 ≤ 1317009180 :=
  append (by decide) (by decide) block_14336_14464 block_14464_14528

theorem cell_14080_14528 : mass 14080 14528 ≤ 2865718775 :=
  append (by decide) (by decide) block_14080_14336 bound_14336_14528

private theorem block_14528_14784 : mass 14528 14784 ≤ 2250958696 :=
  certify 8 14528 0x200c020000201c0200c0202c020000200c02000020140200c02074020000200c02014020000200c0201c020000200c0205c020000200c02000020140200c020000202c0200c02014020000200c020a4020000200c02000020bc0200c0201c020140200c020f4020000200c020140201c0200c020940204c0200c02000020d40200c02034020140200c02044020000200c020140202c0200c021ac020000200c020000201c0200c02184020140200c0202c020000200c02014020000200c02000020000200c0201c020000200c020bc020140200c0204c0201c0200c02014020440200c020340202c0200c02000020000200c02074020140200c0201c020f40200c02014020340200c020440201c0200c02000020000200c02000020140200c02000020000200c02014020000200c0201c020000200c020000202c0200c02 2250958696 (by decide +kernel)

private theorem block_14784_14912 : mass 14784 14912 ≤ 875320464 :=
  certify 7 14784 0x34020440200c020140201c0200c020bc020000200c020d4020000200c02000020140200c0205c020000200c02014021ac0200c02000020000200c021640201c0200c0214c020140200c020000207c0200c02014020000200c0202c020940200c0201c020000200c02000020140200c020000201c0200c02014020000200c020ec020340200c021c40204c0200c02000020140200c0201c0205c0200c0201402 875320464 (by decide +kernel)

private theorem block_14912_14976 : mass 14912 14976 ≤ 468384538 :=
  certify 6 14912 0x140200c0202c020000200c02014020340200c0201c020000200c0204c020000200c02000020140200c0210c020000200c02014021b40200c020000202c0200c02000020ac0200c0201c020140200c02 468384538 (by decide +kernel)

private theorem block_14976_14984 : mass 14976 14984 ≤ 66742308 :=
  certify 3 14976 0x211c0200c0204402 66742308 (by decide +kernel)

private theorem block_14984_14988 : mass 14984 14988 ≤ 0 :=
  certify 2 14984 0x1c0200c02 0 (by decide +kernel)

private theorem block_14988_14989 : mass 14988 14989 ≤ 0 :=
  certify 0 14988 0x2 0 (by decide +kernel)

private theorem bound_14784_14976 : mass 14784 14976 ≤ 1343705002 :=
  append (by decide) (by decide) block_14784_14912 block_14912_14976

private theorem bound_14528_14976 : mass 14528 14976 ≤ 3594663698 :=
  append (by decide) (by decide) block_14528_14784 bound_14784_14976

private theorem bound_14984_14989 : mass 14984 14989 ≤ 0 :=
  append (by decide) (by decide) block_14984_14988 block_14988_14989

private theorem bound_14976_14989 : mass 14976 14989 ≤ 66742308 :=
  append (by decide) (by decide) block_14976_14984 bound_14984_14989

theorem cell_14528_14989 : mass 14528 14989 ≤ 3661406006 :=
  append (by decide) (by decide) bound_14528_14976 bound_14976_14989

private theorem block_14989_15245 : mass 14989 15245 ≤ 1652531984 :=
  certify 8 14989 0x8030080000807008030080500800008030086100800008030080d0081f00803008000080500803008070084300803008050081700803008000080700803008000080b00803008000080500803008110082b00803008050080000803008070081d008030083b00800008030081700805008030086d0080000803008050081300803008000080000803008250080000803008070080500803008000080d008030080500807008030081d00800008030080b00800008030081f0080500803008000084f008030080500800008030081100800008030080000807008030080d0080500803008000080b00803008050080000803008650082900803008070080d008030080b00805008030080000807008030080500853008030081700800008030080000811008030082b0080500803008070083500803008050080b008030080d 1652531984 (by decide +kernel)

private theorem block_15245_15373 : mass 15245 15373 ≤ 1045406273 :=
  certify 7 15245 0x813008030080b0080500803008000080000803008050080d00803008000086700803008430081700803008070080500803008000080000803008050080700803008000081100803008000083d008030080000805008030080b0080000803008050082900803008000080000803008110080700803008000080500803008000080000803008050080000803008000080b008030080700865008030084f00805 1045406273 (by decide +kernel)

private theorem block_15373_15437 : mass 15373 15437 ≤ 454693729 :=
  certify 6 15373 0x8030080b0080d00803008000080500803008070081100803008050080000803008130080700803008490080000803008590080500803008000080b0080300805008000080300807008000080300800 454693729 (by decide +kernel)

private theorem block_15437_15453 : mass 15437 15453 ≤ 194246024 :=
  certify 4 15437 0x8000080700803008050080000803008000082b 194246024 (by decide +kernel)

private theorem block_15453_15461 : mass 15453 15461 ≤ 0 :=
  certify 3 15453 0x8030080d0080500803 0 (by decide +kernel)

private theorem block_15461_15465 : mass 15461 15465 ≤ 64678870 :=
  certify 2 15461 0x80700800 64678870 (by decide +kernel)

private theorem block_15465_15466 : mass 15465 15466 ≤ 0 :=
  certify 0 15465 0x3 0 (by decide +kernel)

private theorem bound_15245_15437 : mass 15245 15437 ≤ 1500100002 :=
  append (by decide) (by decide) block_15245_15373 block_15373_15437

private theorem bound_14989_15437 : mass 14989 15437 ≤ 3152631986 :=
  append (by decide) (by decide) block_14989_15245 bound_15245_15437

private theorem bound_15437_15461 : mass 15437 15461 ≤ 194246024 :=
  append (by decide) (by decide) block_15437_15453 block_15453_15461

private theorem bound_15461_15466 : mass 15461 15466 ≤ 64678870 :=
  append (by decide) (by decide) block_15461_15465 block_15465_15466

private theorem bound_15437_15466 : mass 15437 15466 ≤ 258924894 :=
  append (by decide) (by decide) bound_15437_15461 bound_15461_15466

theorem cell_14989_15466 : mass 14989 15466 ≤ 3411556880 :=
  append (by decide) (by decide) bound_14989_15437 bound_15437_15466

private theorem block_15466_15722 : mass 15466 15722 ≤ 1603625658 :=
  certify 8 15466 0x13c0202c0200c020140204c0200c0205c021c40200c020a40201c0200c0202c020140200c02034020740200c02014020000200c02000020f40200c0201c020000200c02000020140200c020000201c0200c020140202c0200c02000020000200c02000020000200c0204c020140200c0201c020000200c02014020440200c020000201c0200c020340210c0200c02000020140200c020000204c0200c020140207c0200c0201c0202c0200c02000020000200c02094020140200c0205c020000200c020140213c0200c02000020bc0200c0219c020000200c0201c020140200c02000020a40200c020140201c0200c020d4020000200c0204c0202c0200c020ec020140200c02000020340200c02014020940200c0202c020000200c020000201c0200c02044020140200c021c40205c0200c02014020000200c0207c0200002 1603625658 (by decide +kernel)

private theorem block_15722_15850 : mass 15722 15850 ≤ 1014492341 :=
  certify 7 15722 0xc02034020140200c0201c020bc0200c020140211c0200c0202c0201c0200c02000020340200c02000020140200c02184020000200c02014020000200c0201c020000200c02044020000200c02000020140200c020ac0207c0200c02014020000200c02034020000200c0202c020000200c0201c020140200c0204c020000200c020140201c0200c02000020000200c02000020000200c02000020140200c02 1014492341 (by decide +kernel)

private theorem block_15850_15914 : mass 15850 15914 ≤ 503485601 :=
  certify 6 15850 0x201c0200c02000020140200c02000020340200c020140205c0200c02000020000200c0201c020000200c02000020140200c020ec0201c0200c02014020740200c02000021940200c0214c0202c02 503485601 (by decide +kernel)

private theorem block_15914_15946 : mass 15914 15946 ≤ 188367320 :=
  certify 5 15914 0xc021ac0204c0200c02000020140200c02164020440200c02014020000200c020000202c0200c02 188367320 (by decide +kernel)

private theorem block_15946_15954 : mass 15946 15954 ≤ 0 :=
  certify 3 15946 0x1c0200c020a40209402 0 (by decide +kernel)

private theorem block_15954_15956 : mass 15954 15956 ≤ 0 :=
  certify 1 15954 0x1402 0 (by decide +kernel)

private theorem block_15956_15957 : mass 15956 15957 ≤ 0 :=
  certify 0 15956 0x2 0 (by decide +kernel)

private theorem bound_15722_15914 : mass 15722 15914 ≤ 1517977942 :=
  append (by decide) (by decide) block_15722_15850 block_15850_15914

private theorem bound_15466_15914 : mass 15466 15914 ≤ 3121603600 :=
  append (by decide) (by decide) block_15466_15722 bound_15722_15914

private theorem bound_15914_15954 : mass 15914 15954 ≤ 188367320 :=
  append (by decide) (by decide) block_15914_15946 block_15946_15954

private theorem bound_15954_15957 : mass 15954 15957 ≤ 0 :=
  append (by decide) (by decide) block_15954_15956 block_15956_15957

private theorem bound_15914_15957 : mass 15914 15957 ≤ 188367320 :=
  append (by decide) (by decide) bound_15914_15954 bound_15954_15957

theorem cell_15466_15957 : mass 15466 15957 ≤ 3309970920 :=
  append (by decide) (by decide) bound_15466_15914 bound_15914_15957

private theorem block_15957_16213 : mass 15957 16213 ≤ 1554859492 :=
  certify 8 15957 0x80d00803008130080500803008110086100803008050080000803008000080000803008000080b008030080700805008030086700813008030080500807008030080b0086b008030081d0081f00803008430080500803008000080000803008050080d008030087f00800008030081700807008030084700805008030080000859008030080500800008030081100800008030080700800008030080000805008030080d0080700803008050080000803008000080000803008000080000803008000080500803008070080b00803008050083d008030082b00807008030080000811008030080b00805008030082500853008030080500843008030080700800008030080d0080000803008110080500803008000083b00803008050080b00803008130080d008030080000800008030080700805008030080b0080000803 1554859492 (by decide +kernel)

private theorem block_16213_16341 : mass 16213 16341 ≤ 737581339 :=
  certify 7 16213 0x80000811008030080000807008030081d0080500803008130080000803008050080b008030082f00817008030080700800008030082b00805008030080b0080700803008050081300803008490082900803008000083500803008000080500803008070084700803008050080000803008000080700803008250086d008030080d00805008030080000800008030080500800008030080700800008030081f 737581339 (by decide +kernel)

private theorem block_16341_16405 : mass 16341 16405 ≤ 305537690 :=
  certify 6 16341 0x82f008030081700813008030080d0082500803008070080500803008000080b00803008050080700803008000080d008030080000800008030080b0080500803008530080000803008050083b00803 305537690 (by decide +kernel)

private theorem block_16405_16437 : mass 16405 16437 ≤ 304473391 :=
  certify 5 16405 0x80500800008030080700800008030080b0080000803008000080500803008000083d0080300805 304473391 (by decide +kernel)

private theorem block_16437_16453 : mass 16437 16453 ≤ 121587941 :=
  certify 4 16437 0x80000803008000080500803008290081100803 121587941 (by decide +kernel)

private theorem block_16453_16461 : mass 16453 16461 ≤ 60779190 :=
  certify 3 16453 0x86d008070080300800 60779190 (by decide +kernel)

private theorem block_16461_16463 : mass 16461 16463 ≤ 0 :=
  certify 1 16461 0x803 0 (by decide +kernel)

private theorem block_16463_16464 : mass 16463 16464 ≤ 0 :=
  certify 0 16463 0x65 0 (by decide +kernel)

private theorem bound_15957_16341 : mass 15957 16341 ≤ 2292440831 :=
  append (by decide) (by decide) block_15957_16213 block_16213_16341

private theorem bound_16341_16437 : mass 16341 16437 ≤ 610011081 :=
  append (by decide) (by decide) block_16341_16405 block_16405_16437

private theorem bound_15957_16437 : mass 15957 16437 ≤ 2902451912 :=
  append (by decide) (by decide) bound_15957_16341 bound_16341_16437

private theorem bound_16437_16461 : mass 16437 16461 ≤ 182367131 :=
  append (by decide) (by decide) block_16437_16453 block_16453_16461

private theorem bound_16461_16464 : mass 16461 16464 ≤ 0 :=
  append (by decide) (by decide) block_16461_16463 block_16463_16464

private theorem bound_16437_16464 : mass 16437 16464 ≤ 182367131 :=
  append (by decide) (by decide) bound_16437_16461 bound_16461_16464

theorem cell_15957_16464 : mass 15957 16464 ≤ 3084819043 :=
  append (by decide) (by decide) bound_15957_16437 bound_16437_16464

private theorem block_16464_16720 : mass 16464 16720 ≤ 1506208737 :=
  certify 8 16464 0xc02124020140200c020440201c0200c02014020000200c02000020ec0200c02000020000200c0202c020140200c0201c020340200c02014020000200c0213c0201c0200c0204c020000200c02000020140200c02000020000200c020140202c0200c0201c021fc0200c02000020000200c02034020140200c0202c020000200c02014020940200c02044020000200c02000020340200c0201c020140200c020bc020d40200c020140201c0200c020ec0202c0200c02000021240200c02000020140200c02000020740200c02014020000200c02034020000200c0211c0201c0200c0205c020140200c020f4020000200c02014020340200c020000214c0200c0201c0202c0200c02044020140200c020740201c0200c02014020000200c0202c020000200c020d4020000200c02000020140200c0201c020ac0200c0201402 1506208737 (by decide +kernel)

private theorem block_16720_16976 : mass 16720 16976 ≤ 1364794565 :=
  certify 8 16720 0x140202c0200c0211c0204c0200c020000201c0200c0207c020140200c0202c020440200c02014020000200c02034020000200c0201c020000200c02000020140200c020000201c0200c02014020340200c020940202c0200c02000020000200c020f4020140200c0201c020000200c02014020000200c020000201c0200c020bc020000200c02194020140200c020340205c0200c020140204c0200c0201c020440200c020000202c0200c021c4020140200c02000020000200c02014020000200c0202c0210c0200c02044020000200c0201c020140200c020d4021ac0200c020140201c0200c0219c020000200c02034021840200c0204c020140200c0207c020a40200c02014020000200c02000020340200c0202c0201c0200c02000020140200c020000204c0200c02014020740200c02000020ac0200c0201c0205c02 1364794565 (by decide +kernel)

private theorem block_16976_16984 : mass 16976 16984 ≤ 117785631 :=
  certify 3 16976 0xc02000020000200c02 117785631 (by decide +kernel)

private theorem block_16984_16988 : mass 16984 16988 ≤ 58868547 :=
  certify 2 16984 0x201402 58868547 (by decide +kernel)

private theorem bound_16464_16976 : mass 16464 16976 ≤ 2871003302 :=
  append (by decide) (by decide) block_16464_16720 block_16720_16976

private theorem bound_16976_16988 : mass 16976 16988 ≤ 176654178 :=
  append (by decide) (by decide) block_16976_16984 block_16984_16988

theorem cell_16464_16988 : mass 16464 16988 ≤ 3047657480 :=
  append (by decide) (by decide) bound_16464_16976 bound_16976_16988

private theorem block_16988_17244 : mass 16988 17244 ≤ 1519178354 :=
  certify 8 16988 0xac0200c020000202c0200c0204c020000200c0201c020140200c020440210c0200c020140201c0200c02000020000200c020000219c0200c02074020140200c02000020000200c02014020000200c020a4021640200c020340201c0200c02000020140200c0220c020000200c02014020440200c0202c020340200c0201c020f40200c02000020140200c020940201c0200c02014020000200c02044020000200c021b40211c0200c02000020140200c0201c020000200c02014020000200c0205c0201c0200c0202c0204c0200c02000020140200c020ac020340200c02014021c40200c0201c020940200c02000020440200c02000020140200c020000202c0200c02014020000200c02000020000200c02074020000200c0201c020140200c02000021240200c020140201c0200c021640205c0200c02000020340200c02 1519178354 (by decide +kernel)

private theorem block_17244_17500 : mass 17244 17500 ≤ 1667509034 :=
  certify 8 17244 0xc02000020140200c02000020000200c02014020000200c0201c020000200c02194020000200c02000020140200c0204c020340200c020140207c0200c02000021240200c02000021ac0200c0201c020140200c02000020740200c020140201c0200c02000020000200c0202c0205c0200c02034020140200c02000021fc0200c02014020000200c02000020000200c020000201c0200c02000020140200c020740202c0200c02014021840200c02000020440200c0201c020000200c0202c020140200c020000201c0200c02014020000200c02034020000200c02044020000200c02000020140200c0201c0204c0200c020140202c0200c020000201c0200c02000020000200c020ec020140200c0202c020940200c020140205c0200c0201c0207c0200c020f4020a40200c02000020140200c02034020bc0200c0201402 1667509034 (by decide +kernel)

private theorem block_17500_17516 : mass 17500 17516 ≤ 57113485 :=
  certify 4 17500 0x140214c0200c020000201c0200c0205c0202c02 57113485 (by decide +kernel)

private theorem block_17516_17524 : mass 17516 17524 ≤ 57080884 :=
  certify 3 17516 0xc0201c020000200c02 57080884 (by decide +kernel)

private theorem block_17524_17526 : mass 17524 17526 ≤ 0 :=
  certify 1 17524 0x1402 0 (by decide +kernel)

private theorem block_17526_17527 : mass 17526 17527 ≤ 0 :=
  certify 0 17526 0x2 0 (by decide +kernel)

private theorem bound_17244_17516 : mass 17244 17516 ≤ 1724622519 :=
  append (by decide) (by decide) block_17244_17500 block_17500_17516

private theorem bound_16988_17516 : mass 16988 17516 ≤ 3243800873 :=
  append (by decide) (by decide) block_16988_17244 bound_17244_17516

private theorem bound_17524_17527 : mass 17524 17527 ≤ 0 :=
  append (by decide) (by decide) block_17524_17526 block_17526_17527

private theorem bound_17516_17527 : mass 17516 17527 ≤ 57080884 :=
  append (by decide) (by decide) block_17516_17524 bound_17524_17527

theorem cell_16988_17527 : mass 16988 17527 ≤ 3300881757 :=
  append (by decide) (by decide) bound_16988_17516 bound_17516_17527

private theorem block_17527_17783 : mass 17527 17783 ≤ 1303171082 :=
  certify 8 17527 0x803008170081d00803008070080d008030086d00805008030080000807008030080500829008030080000800008030080b00871008030080000805008030080700800008030080500825008030080d00807008030080000859008030080000805008030081f0080b00803008050080d008030080700817008030080000800008030080b00805008030082900800008030080500811008030080000800008030087f00813008030080700805008030080d0081f008030080500807008030081100800008030080000843008030084f00805008030080b0080000803008050081d008030080000800008030084900807008030082b0080500803008000080000803008050080000803008000080b00803008070081100803008610080500803008000080700803008050083500803008000080d00803008590082f0080300811 1303171082 (by decide +kernel)

private theorem block_17783_18039 : mass 17783 18039 ≤ 1452447500 :=
  certify 8 17783 0x81100805008030080d0080b00803008050084300803008250082b008030080000807008030080b00805008030082f0082900803008050081300803008000080000803008070080000803008000080500803008000080700803008050080b008030080000800008030080d0081d00803008830080500803008070080000803008050084f00803008000080700803008000080000803008130080500803008000080000803008050080000803008070080b008030081d00800008030081f0080500803008000081300803008050083d008030086b0081100803008000083500803008070080500803008000080d00803008050080700803008000080000803008110080b00803008000080500803008470086700803008050082f008030080b00800008030081300807008030080d00805008030080000800008030080500800 1452447500 (by decide +kernel)

private theorem block_18039_18071 : mass 18039 18071 ≤ 332410032 :=
  certify 5 18039 0x803008070080500803008000080000803008050080700803008000080000803008000080000803 332410032 (by decide +kernel)

private theorem block_18071_18079 : mass 18071 18079 ≤ 55318914 :=
  certify 3 18071 0x800008030080b00811 55318914 (by decide +kernel)

private theorem block_18079_18083 : mass 18079 18083 ≤ 0 :=
  certify 2 18079 0x80300865 0 (by decide +kernel)

private theorem block_18083_18084 : mass 18083 18084 ≤ 0 :=
  certify 0 18083 0xd 0 (by decide +kernel)

private theorem bound_17783_18071 : mass 17783 18071 ≤ 1784857532 :=
  append (by decide) (by decide) block_17783_18039 block_18039_18071

private theorem bound_17527_18071 : mass 17527 18071 ≤ 3088028614 :=
  append (by decide) (by decide) block_17527_17783 bound_17783_18071

private theorem bound_18079_18084 : mass 18079 18084 ≤ 0 :=
  append (by decide) (by decide) block_18079_18083 block_18083_18084

private theorem bound_18071_18084 : mass 18071 18084 ≤ 55318914 :=
  append (by decide) (by decide) block_18071_18079 bound_18079_18084

theorem cell_17527_18084 : mass 17527 18084 ≤ 3143347528 :=
  append (by decide) (by decide) bound_17527_18071 bound_18071_18084

private theorem block_18084_18340 : mass 18084 18340 ≤ 1592438664 :=
  certify 8 18084 0xc0202c020140200c0205c020000200c02014021240200c0201c020340200c02000020000200c02000020140200c02000020740200c020140202c0200c02000020000200c020bc021940200c0201c020140200c0202c020000200c020140201c0200c0204c020000200c02000020000200c0211c020140200c02044020340200c02014020000200c020000202c0200c020000201c0200c02000020140200c020000220c0200c02014021b40200c020000207c0200c0201c020000200c02034020140200c020000201c0200c02014020440200c02000020940200c020a40202c0200c0210c020140200c0201c020000200c02014020000200c0202c0201c0200c02000020000200c02000020140200c02000020000200c02014020ec0200c0201c0204c0200c020ac0205c0200c02000020140200c0213c020000200c0201402 1592438664 (by decide +kernel)

private theorem block_18340_18596 : mass 18340 18596 ≤ 1462213665 :=
  certify 8 18340 0x14020000200c02074020000200c02000020440200c02034020140200c0201c0207c0200c020140204c0200c0210c0201c0200c02000020340200c02044020140200c02000020000200c02014020ac0200c0201c021840200c02000020000200c02000020140200c021ac0214c0200c02014020000200c02034020d40200c020000202c0200c0201c020140200c02000020440200c020140201c0200c0202c020ec0200c02094020000200c02000020140200c020000204c0200c02014020000200c020000219c0200c020000201c0200c02000020140200c02034021c40200c02014020000200c020a40213c0200c0201c020000200c02000020140200c020d40201c0200c020140207c0200c02000020440200c0204c020000200c02000020140200c0201c0202c0200c02014020000200c020ec0201c0200c020340200002 1462213665 (by decide +kernel)

private theorem block_18596_18628 : mass 18596 18628 ≤ 53714348 :=
  certify 5 18596 0xc020140202c0200c020ac020000200c0201c020940200c0205c020140200c0202c0201c0200c02 53714348 (by decide +kernel)

private theorem block_18628_18644 : mass 18628 18644 ≤ 53656705 :=
  certify 4 18628 0x19c0201c0200c02000020140200c0207c0203402 53656705 (by decide +kernel)

private theorem block_18644_18652 : mass 18644 18652 ≤ 0 :=
  certify 3 18644 0xc02044020740200c02 0 (by decide +kernel)

private theorem block_18652_18656 : mass 18652 18656 ≤ 0 :=
  certify 2 18652 0x140205c02 0 (by decide +kernel)

private theorem block_18656_18658 : mass 18656 18658 ≤ 0 :=
  certify 1 18656 0xc02 0 (by decide +kernel)

private theorem block_18658_18659 : mass 18658 18659 ≤ 0 :=
  certify 0 18658 0x2 0 (by decide +kernel)

private theorem bound_18084_18596 : mass 18084 18596 ≤ 3054652329 :=
  append (by decide) (by decide) block_18084_18340 block_18340_18596

private theorem bound_18596_18644 : mass 18596 18644 ≤ 107371053 :=
  append (by decide) (by decide) block_18596_18628 block_18628_18644

private theorem bound_18084_18644 : mass 18084 18644 ≤ 3162023382 :=
  append (by decide) (by decide) bound_18084_18596 bound_18596_18644

private theorem bound_18644_18656 : mass 18644 18656 ≤ 0 :=
  append (by decide) (by decide) block_18644_18652 block_18652_18656

private theorem bound_18656_18659 : mass 18656 18659 ≤ 0 :=
  append (by decide) (by decide) block_18656_18658 block_18658_18659

private theorem bound_18644_18659 : mass 18644 18659 ≤ 0 :=
  append (by decide) (by decide) bound_18644_18656 bound_18656_18659

theorem cell_18084_18659 : mass 18084 18659 ≤ 3162023382 :=
  append (by decide) (by decide) bound_18084_18644 bound_18644_18659

private theorem block_18659_18915 : mass 18659 18915 ≤ 1171768074 :=
  certify 8 18659 0x80000800008030080700805008030082900800008030080500807008030080d0080b00803008170084f008030082b0080500803008710080000803008050080d00803008000086d008030081100807008030082f0080500803008530080000803008050082500803008130084300803008070080b008030081f00805008030080d00807008030080500800008030080b00800008030080000813008030080000805008030080700859008030080500800008030088900807008030081d00849008030080000805008030081100800008030080500800008030080700829008030080b00800008030083d0080500803008610080000803008050080000803008350080d008030083b0080000803008070080500803008000080b008030080500807008030080000813008030084700800008030080b0080500803008000082f 1171768074 (by decide +kernel)

private theorem block_18915_19171 : mass 18915 19171 ≤ 1155297423 :=
  certify 8 18915 0x81d008030080500800008030080700800008030086b0080b008030082900805008030080000800008030080500813008030080b0081f008030080d00800008030080700805008030081d0086100803008050080700803008470080d008030083d00811008030080000805008030080000800008030080500800008030080000817008030080b0080700803008110080500803008000082b008030080500889008030084f00800008030080700800008030083500805008030081700807008030080500800008030080000853008030081f00800008030080b0080500803008070081100803008050082900803008000080700803008000083d008030080d0080500803008430080000803008050080b00803008070080000803008130080d008030081d00805008030080b0081700803008050087f00803008000080000803 1155297423 (by decide +kernel)

private theorem block_19171_19235 : mass 19171 19235 ≤ 364461594 :=
  certify 6 19171 0x803008000080700803008050082f00803008000080b008030080000800008030080000805008030080700849008030080500811008030081f00807008030080000800008030087f008050080300813 364461594 (by decide +kernel)

private theorem block_19235_19251 : mass 19235 19251 ≤ 103933909 :=
  certify 4 19235 0x80000813008030080700847008030080000805 103933909 (by decide +kernel)

private theorem block_19251_19252 : mass 19251 19252 ≤ 0 :=
  certify 0 19251 0x3 0 (by decide +kernel)

private theorem bound_18659_19171 : mass 18659 19171 ≤ 2327065497 :=
  append (by decide) (by decide) block_18659_18915 block_18915_19171

private theorem bound_19235_19252 : mass 19235 19252 ≤ 103933909 :=
  append (by decide) (by decide) block_19235_19251 block_19251_19252

private theorem bound_19171_19252 : mass 19171 19252 ≤ 468395503 :=
  append (by decide) (by decide) block_19171_19235 bound_19235_19252

theorem cell_18659_19252 : mass 18659 19252 ≤ 2795461000 :=
  append (by decide) (by decide) bound_18659_19171 bound_19171_19252

private theorem block_19252_19508 : mass 19252 19508 ≤ 1597910200 :=
  certify 8 19252 0x20140200c02000020440200c02014021940200c02000020340200c020000201c0200c02000020140200c02000020000200c02014020000200c0202c020000200c0201c020d40200c02000020140200c020000201c0200c02014020000200c02000020000200c02000020000200c02000020140200c0201c020340200c02014020000200c0204c0201c0200c0202c020000200c02000020140200c02000020000200c02014020000200c0201c021ac0200c020440204c0200c02034020140200c020940202c0200c020140205c0200c0214c020f40200c02000020340200c0201c020140200c0222c020000200c020140201c0200c02000020ac0200c02184020000200c0205c020140200c02194020000200c020140202c0200c02034020940200c020000201c0200c02000020140200c0202c020000200c020140203402 1597910200 (by decide +kernel)

private theorem block_19508_19764 : mass 19508 19764 ≤ 1221368234 :=
  certify 8 19508 0x200c020000205c0200c02000020000200c0201c020140200c0204c020000200c020140201c0200c021b4020000200c0202c020340200c02000020140200c0205c020000200c02014020440200c02000020000200c020bc0201c0200c02000020140200c020000202c0200c020140219c0200c020340211c0200c0201c020000200c0202c020140200c020ac0201c0200c02014020340200c020a4021240200c020740210c0200c0204c020140200c0201c0205c0200c020140202c0200c020000201c0200c02000020440200c02000020140200c0202c0204c0200c02014020000200c0201c020000200c0205c020000200c02044020140200c0207c020000200c02014020000200c021c40202c0200c02000020000200c0201c020140200c02000020ec0200c020140201c0200c0220c020740200c02034021b40200c02 1221368234 (by decide +kernel)

private theorem block_19764_19828 : mass 19764 19828 ≤ 252517746 :=
  certify 6 19764 0xc02014020ac0200c020000201c0200c020000202c0200c02074020140200c02000020340200c02014020000200c0201c020bc0200c021240220c0200c02000020140200c02044020d40200c0201402 252517746 (by decide +kernel)

private theorem block_19828_19860 : mass 19828 19860 ≤ 151166514 :=
  certify 5 19828 0x1c0200c02014020000200c0205c021640200c02000020000200c0214c020140200c0201c0213c02 151166514 (by decide +kernel)

private theorem block_19860_19864 : mass 19860 19864 ≤ 50349933 :=
  certify 2 19860 0xc0200002 50349933 (by decide +kernel)

private theorem bound_19252_19764 : mass 19252 19764 ≤ 2819278434 :=
  append (by decide) (by decide) block_19252_19508 block_19508_19764

private theorem bound_19828_19864 : mass 19828 19864 ≤ 201516447 :=
  append (by decide) (by decide) block_19828_19860 block_19860_19864

private theorem bound_19764_19864 : mass 19764 19864 ≤ 454034193 :=
  append (by decide) (by decide) block_19764_19828 bound_19828_19864

theorem cell_19252_19864 : mass 19252 19864 ≤ 3273312627 :=
  append (by decide) (by decide) bound_19252_19764 bound_19764_19864

private theorem block_19864_20120 : mass 19864 20120 ≤ 1400038005 :=
  certify 8 19864 0x2c020000200c020000201c0200c02000020140200c02000021940200c020140211c0200c02000020d40200c0201c020ac0200c02044020140200c020000201c0200c02014020000200c020340207c0200c0202c020000200c02000020140200c0201c020740200c02014020340200c020000201c0200c02000020000200c02094020140200c020000202c0200c020140214c0200c0201c020000200c02000020000200c0202c020140200c02034020000200c02014020000200c0204c020a40200c02000020000200c0201c020140200c0211c020000200c020140201c0200c021fc020000200c0207c0204c0200c02000020140200c0202c020000200c02014020000200c020ac020440200c020340201c0200c02194020140200c02000020000200c02014020ec0200c0219c0202c0200c0201c0207c0200c020000201402 1400038005 (by decide +kernel)

private theorem block_20120_20376 : mass 20120 20376 ≤ 1333376819 :=
  certify 8 20120 0x140200c02034020000200c020140201c0200c02000020000200c02000020bc0200c02000020140200c020000202c0200c02014020000200c02074020000200c020000201c0200c0202c020140200c0204c0205c0200c020140213c0200c020d4020000200c0201c0219c0200c02000020140200c020440201c0200c020140202c0200c02000020340200c0205c020000200c020bc020140200c0201c020000200c020140207c0200c020940201c0200c02000020000200c021c4020140200c02124020000200c02014020440200c0201c0202c0200c02164020000200c0204c020140200c020f4020340200c02014020000200c02044020000200c020000205c0200c0201c020140200c020000204c0200c020140201c0200c02000020000200c020000202c0200c02034020140200c020a4020000200c02014020000200c02 1333376819 (by decide +kernel)

private theorem block_20376_20440 : mass 20376 20440 ≤ 294045716 :=
  certify 6 20376 0xc021ac020140200c020000207c0200c02014020340200c0201c020440200c02224020000200c02000020140200c0205c020000200c02014020000200c020000204c0200c0202c021640200c0201c02 294045716 (by decide +kernel)

private theorem block_20440_20472 : mass 20440 20472 ≤ 97837786 :=
  certify 5 20440 0x2c0200c02184020140200c0201c020a40200c02014021c40200c0202c0201c0200c020000200002 97837786 (by decide +kernel)

private theorem block_20472_20488 : mass 20472 20488 ≤ 146486763 :=
  certify 4 20472 0xc02014020000200c02000020000200c020ec02 146486763 (by decide +kernel)

private theorem block_20488_20492 : mass 20488 20492 ≤ 0 :=
  certify 2 20488 0x7c0201c02 0 (by decide +kernel)

private theorem block_20492_20494 : mass 20492 20494 ≤ 0 :=
  certify 1 20492 0xc02 0 (by decide +kernel)

private theorem block_20494_20495 : mass 20494 20495 ≤ 0 :=
  certify 0 20494 0x2 0 (by decide +kernel)

private theorem bound_19864_20376 : mass 19864 20376 ≤ 2733414824 :=
  append (by decide) (by decide) block_19864_20120 block_20120_20376

private theorem bound_20376_20472 : mass 20376 20472 ≤ 391883502 :=
  append (by decide) (by decide) block_20376_20440 block_20440_20472

private theorem bound_19864_20472 : mass 19864 20472 ≤ 3125298326 :=
  append (by decide) (by decide) bound_19864_20376 bound_20376_20472

private theorem bound_20472_20492 : mass 20472 20492 ≤ 146486763 :=
  append (by decide) (by decide) block_20472_20488 block_20488_20492

private theorem bound_20492_20495 : mass 20492 20495 ≤ 0 :=
  append (by decide) (by decide) block_20492_20494 block_20494_20495

private theorem bound_20472_20495 : mass 20472 20495 ≤ 146486763 :=
  append (by decide) (by decide) bound_20472_20492 bound_20492_20495

theorem cell_19864_20495 : mass 19864 20495 ≤ 3271785089 :=
  append (by decide) (by decide) bound_19864_20472 bound_20472_20495

private theorem block_20495_20751 : mass 20495 20751 ≤ 1163334832 :=
  certify 8 20495 0x8000080000803008000080700803008590080500803008000081300803008050081100803008000080000803008070088b008030080000805008030087f00807008030080500800008030081100889008030080d0080000803008170080500803008070080b00803008050080000803008490080700803008130086b008030080b0080500803008000080000803008050082f00803008070080000803008290081100803008350080500803008000082500803008050080b00803008000082b00803008000083b008030080700805008030080b0080d00803008050080700803008430088300803008000081d008030083d0080500803008000080000803008050080000803008130080b008030080000807008030080d0080500803008000081100803008050084900803008000080000803008070080d008030086700805 1163334832 (by decide +kernel)

private theorem block_20751_21007 : mass 20751 21007 ≤ 1149421917 :=
  certify 8 20751 0x80500803008000080b008030080500807008030088b0081f008030080000800008030080b0080500803008430080d008030080500800008030080000813008030081700807008030080000805008030082b0080000803008050080b008030080000811008030080700800008030080d00805008030080b0080700803008050080000803008000080000803008110080d008030080000805008030080700800008030080500800008030082900807008030081f00817008030080000805008030081d00800008030080500813008030080700843008030085300825008030083b00805008030082f0086d00803008050080d00803008000080000803008470080b008030080700805008030081100800008030080500807008030080b0084f008030080000800008030081300805008030080d0080000803008050080000803 1149421917 (by decide +kernel)

private theorem block_21007_21135 : mass 21007 21135 ≤ 617423512 :=
  certify 7 21007 0x8070080b00803008250080500803008000080700803008050082b008030080b00800008030082f0080000803008110080500803008070080000803008050081d008030086b00807008030080d0081300803008000080500803008000080000803008050082500803008070080d008030080b00835008030086d008050080300800008110080300805008000080300800008000080300800008000080300807 617423512 (by decide +kernel)

private theorem block_21135_21143 : mass 21135 21143 ≤ 47305928 :=
  certify 3 21135 0x803008000081700803 47305928 (by decide +kernel)

private theorem block_21143_21145 : mass 21143 21145 ≤ 47296978 :=
  certify 1 21143 0x800 47296978 (by decide +kernel)

private theorem block_21145_21146 : mass 21145 21146 ≤ 0 :=
  certify 0 21145 0x5 0 (by decide +kernel)

private theorem bound_20751_21135 : mass 20751 21135 ≤ 1766845429 :=
  append (by decide) (by decide) block_20751_21007 block_21007_21135

private theorem bound_20495_21135 : mass 20495 21135 ≤ 2930180261 :=
  append (by decide) (by decide) block_20495_20751 bound_20751_21135

private theorem bound_21143_21146 : mass 21143 21146 ≤ 47296978 :=
  append (by decide) (by decide) block_21143_21145 block_21145_21146

private theorem bound_21135_21146 : mass 21135 21146 ≤ 94602906 :=
  append (by decide) (by decide) block_21135_21143 bound_21143_21146

theorem cell_20495_21146 : mass 20495 21146 ≤ 3024783167 :=
  append (by decide) (by decide) bound_20495_21135 bound_21135_21146

private theorem block_21146_21402 : mass 21146 21402 ≤ 1269145712 :=
  certify 8 21146 0x200c02000020140200c02000021240200c02014020000200c02000020000200c0202c0201c0200c0205c020140200c020a4020340200c020140220c0200c02094020000200c0201c020000200c0204c020140200c0214c0201c0200c02014020000200c02000020000200c02000021940200c0202c020140200c0201c0204c0200c02014021ac0200c020f40201c0200c02000020340200c02000020140200c02164020000200c020140202c0200c0201c020740200c020d40213c0200c02000020140200c0202c0210c0200c02014020440200c02034020000200c0204c020000200c0201c020140200c02000021fc0200c020140201c0200c020440202c0200c02000020000200c02000020140200c020ec020000200c020140207c0200c02000020f40200c020000201c0200c02000020140200c02034020000200c02 1269145712 (by decide +kernel)

private theorem block_21402_21658 : mass 21402 21658 ≤ 1299944965 :=
  certify 8 21402 0xc02014020ec0200c02000020000200c0205c020440200c0201c020140200c02184020ac0200c020140201c0200c02034020000200c02000020000200c02044020140200c02000020000200c020140202c0200c02000020000200c021c40201c0200c02000020140200c0202c020000200c02014020000200c02000020000200c0201c0205c0200c02074020140200c020340201c0200c02014020f40200c020000202c0200c02000020000200c02000020140200c0201c022240200c02014020000200c020000201c0200c02000020000200c02000020140200c02000020bc0200c02014021b40200c0201c020000200c020340202c0200c020ac020140200c0204c021640200c02014020a40200c0202c020340200c02000020740200c0201c020140200c0207c020000200c020140201c0200c0213c020000200c0204402 1299944965 (by decide +kernel)

private theorem block_21658_21786 : mass 21658 21786 ≤ 552398680 :=
  certify 7 21658 0x140200c0205c020740200c02014020000200c0202c020000200c0201c020bc0200c02000020140200c020000201c0200c02014020440200c02000020000200c0219c0207c0200c02000020140200c0201c020940200c02014020000200c020440201c0200c0202c020000200c02034020140200c021b40205c0200c02014020000200c0201c020d40200c02000020340200c020bc020140200c020000202c02 552398680 (by decide +kernel)

private theorem block_21786_21818 : mass 21786 21818 ≤ 183473660 :=
  certify 5 21786 0x20140200c02044021c40200c02014020000200c020000211c0200c0204c0201c0200c0200002 183473660 (by decide +kernel)

private theorem bound_21146_21658 : mass 21146 21658 ≤ 2569090677 :=
  append (by decide) (by decide) block_21146_21402 block_21402_21658

private theorem bound_21658_21818 : mass 21658 21818 ≤ 735872340 :=
  append (by decide) (by decide) block_21658_21786 block_21786_21818

theorem cell_21146_21818 : mass 21146 21818 ≤ 3304963017 :=
  append (by decide) (by decide) bound_21146_21658 bound_21658_21818

private theorem block_21818_22074 : mass 21818 22074 ≤ 1229837830 :=
  certify 8 21818 0x200c02074020000200c02000020340200c0201c020140200c02000020440200c020140201c0200c02000020000200c0202c020000200c02000020140200c0204c021840200c02014020000200c02034020ec0200c020000201c0200c02000020140200c020000202c0200c02014020340200c0207c020000200c0201c021fc0200c0202c020140200c020000201c0200c02014020740200c020bc020440200c02000020940200c02000020140200c0201c020000200c020140202c0200c0205c0201c0200c02044020000200c0204c020140200c0202c020f40200c02014020000200c0201c020ac0200c0213c020000200c0220c020140200c020000204c0200c02014020000200c020000202c0200c02034020000200c0201c020140200c02000020000200c020140201c0200c0214c020340200c0222c020000200c02 1229837830 (by decide +kernel)

private theorem block_22074_22330 : mass 22074 22330 ≤ 1171476674 :=
  certify 8 22074 0xc0214c020140200c020340202c0200c02014020d40200c0201c020000200c02000020740200c0202c020140200c020000207c0200c02014020000200c02000020000200c02000020000200c0201c020140200c021c4020000200c020140201c0200c0204c020000200c020340205c0200c02094020140200c0202c020000200c020140211c0200c02044020340200c021840201c0200c020d4020140200c022540213c0200c02014020000200c020000202c0200c0201c020a40200c0210c020140200c020000201c0200c02014020940200c02000020000200c02000020440200c02000020140200c0201c020340200c02014020000200c020000201c0200c020000202c0200c02044020140200c02000020000200c020140205c0200c0201c0204c0200c02000020000200c02034020140200c0211c020000200c0201402 1171476674 (by decide +kernel)

private theorem block_22330_22458 : mass 22330 22458 ≤ 535755595 :=
  certify 7 22330 0x440200c020000202c0200c02000020140200c020000204c0200c02014020000200c0202c020a40200c020440201c0200c02074020140200c02124020000200c02014020ac0200c02034020000200c0201c020000200c020f4020140200c020000201c0200c02014020340200c02000020000200c0202c020ec0200c0213c020140200c0201c020000200c02014020000200c021640201c0200c0205c0222402 535755595 (by decide +kernel)

private theorem block_22458_22490 : mass 22458 22490 ≤ 133465823 :=
  certify 5 22458 0xac021c40200c02000020000200c0201c020140200c0205c020000200c020140201c0200c0209402 133465823 (by decide +kernel)

private theorem block_22490_22506 : mass 22490 22506 ≤ 44442470 :=
  certify 4 22490 0x140200c02000022540200c020140214c0200c02 44442470 (by decide +kernel)

private theorem block_22506_22510 : mass 22506 22510 ≤ 0 :=
  certify 2 22506 0xc0211c02 0 (by decide +kernel)

private theorem block_22510_22512 : mass 22510 22512 ≤ 44422727 :=
  certify 1 22510 0x2 44422727 (by decide +kernel)

private theorem bound_22074_22458 : mass 22074 22458 ≤ 1707232269 :=
  append (by decide) (by decide) block_22074_22330 block_22330_22458

private theorem bound_21818_22458 : mass 21818 22458 ≤ 2937070099 :=
  append (by decide) (by decide) block_21818_22074 bound_22074_22458

private theorem bound_22458_22506 : mass 22458 22506 ≤ 177908293 :=
  append (by decide) (by decide) block_22458_22490 block_22490_22506

private theorem bound_22506_22512 : mass 22506 22512 ≤ 44422727 :=
  append (by decide) (by decide) block_22506_22510 block_22510_22512

private theorem bound_22458_22512 : mass 22458 22512 ≤ 222331020 :=
  append (by decide) (by decide) bound_22458_22506 bound_22506_22512

theorem cell_21818_22512 : mass 21818 22512 ≤ 3159401119 :=
  append (by decide) (by decide) bound_21818_22458 bound_22458_22512

private theorem block_22512_22768 : mass 22512 22768 ≤ 1148034341 :=
  certify 8 22512 0xc02014020340200c0202c0201c0200c020f4020000200c0205c020140200c02000020000200c02014021fc0200c0201c020000200c0207c020000200c02000020140200c02034020000200c02014021240200c02000020000200c0202c020000200c0201c020140200c02094020000200c020140201c0200c020000204c0200c0220c020440200c0222c020140200c020000202c0200c02014020000200c02000020000200c020340201c0200c0202c020140200c02000020000200c02014020000200c0205c020340200c0201c021840200c020ec020140200c0204c0201c0200c020140202c0200c0210c021ac0200c02000020000200c02000020140200c0201c020440200c020140204c0200c020000201c0200c02000020000200c0207c020140200c02000020340200c02014021940200c0201c0202c0200c020bc02 1148034341 (by decide +kernel)

private theorem block_22768_23024 : mass 22768 23024 ≤ 1091863701 :=
  certify 8 22768 0x1c020000200c02000020140200c020000201c0200c02014020000200c021b4020340200c020000214c0200c021fc020140200c0201c0202c0200c02014020000200c0219c0201c0200c02000020000200c0202c020140200c020ec020d40200c02014020000200c0201c020000200c020440205c0200c02194020140200c02000020340200c020140202c0200c0207c020000200c02094020000200c0201c020140200c0202c020bc0200c020140201c0200c02224020000200c02164020000200c02034020140200c02000020000200c02014020000200c021240202c0200c020d40201c0200c020a4020140200c02044020940200c02014020740200c0204c020000200c0201c020000200c02000020140200c0225c0201c0200c020140205c0200c02034020000200c020000202c0200c02000020140200c0201c0200002 1091863701 (by decide +kernel)

private theorem block_23024_23152 : mass 23024 23152 ≤ 650108262 :=
  certify 7 23024 0xc0201c0213c0200c02000021240200c02044020140200c02000021940200c020140204c0200c020f4020000200c020740202c0200c0201c020140200c02034020000200c020140201c0200c0202c020000200c020a4020000200c020bc020140200c02000020440200c02014020000200c02000020000200c020000201c0200c0204c020140200c02000020000200c020140207c0200c02000020000200c02 650108262 (by decide +kernel)

private theorem block_23152_23216 : mass 23152 23216 ≤ 345017395 :=
  certify 6 23152 0x140222c0200c020000205c0200c02000020000200c02000020140200c0201c020000200c02014021840200c020340201c0200c02000020440200c02000020140200c0204c020000200c020140203402 345017395 (by decide +kernel)

private theorem block_23216_23224 : mass 23216 23224 ≤ 0 :=
  certify 3 23216 0xc0202c0201c0200c02 0 (by decide +kernel)

private theorem block_23224_23226 : mass 23224 23226 ≤ 0 :=
  certify 1 23224 0x1402 0 (by decide +kernel)

private theorem block_23226_23227 : mass 23226 23227 ≤ 0 :=
  certify 0 23226 0x2 0 (by decide +kernel)

private theorem bound_22768_23152 : mass 22768 23152 ≤ 1741971963 :=
  append (by decide) (by decide) block_22768_23024 block_23024_23152

private theorem bound_22512_23152 : mass 22512 23152 ≤ 2890006304 :=
  append (by decide) (by decide) block_22512_22768 bound_22768_23152

private theorem bound_23152_23224 : mass 23152 23224 ≤ 345017395 :=
  append (by decide) (by decide) block_23152_23216 block_23216_23224

private theorem bound_23224_23227 : mass 23224 23227 ≤ 0 :=
  append (by decide) (by decide) block_23224_23226 block_23226_23227

private theorem bound_23152_23227 : mass 23152 23227 ≤ 345017395 :=
  append (by decide) (by decide) bound_23152_23224 bound_23224_23227

theorem cell_22512_23227 : mass 22512 23227 ≤ 3235023699 :=
  append (by decide) (by decide) bound_22512_23152 bound_23152_23227

private theorem block_23227_23483 : mass 23227 23483 ≤ 899528707 :=
  certify 8 23227 0x8030083500811008030080000807008030081f00805008030081d0080000803008050082f00803008830080000803008070080b00803008170080500803008000080700803008050083b008030080b00800008030080d0082900803008590080500803008070080000803008050089500803008130080700803008430086700803008610080500803008000080000803008050083d008030080700800008030080b0081300803008250080500803008110080000803008050080000803008290080000803008530080000803008070080500803008000080b008030080500807008030081700800008030080000800008030080b00805008030081f00800008030080500811008030080000835008030082b00807008030080d0080500803008000084300803008050080b00803008110081300803008070080d0080300800 899528707 (by decide +kernel)

private theorem block_23483_23739 : mass 23483 23739 ≤ 1101554755 :=
  certify 8 23483 0x8070080500803008130083d00803008050080700803008000082500803008170088300803008970080500803008890080d008030080500813008030080000800008030080b00807008030080000805008030080000800008030080500800008030083b00829008030080700843008030080d00805008030082f0080700803008050080000803008000080000803008000080d008030080b0080500803008070080000803008050080000803008000080700803008000081f00803008670080500803008000081100803008050080b008030080700800008030080000800008030080000805008030080b0080000803008050080d008030080000800008030086500800008030080700805008030082b0081d00803008050080700803008000080b008030081300847008030080000805008030080d00853008030080500817 1101554755 (by decide +kernel)

private theorem block_23739_23867 : mass 23739 23867 ≤ 630509708 :=
  certify 7 23739 0x803008070086b008030080000805008030081100807008030080500871008030081f0080b008030080000800008030080000805008030080700800008030080500800008030081d00807008030080d0080000803008350080500803008250080000803008050081100803008070080d00803008000080b008030080000805008030080000817008030080500800008030080b0080000803008000080000803 630509708 (by decide +kernel)

private theorem block_23867_23931 : mass 23867 23931 ≤ 418469839 :=
  certify 6 23867 0x80000847008030082f0081300803008000080500803008000080000803008050080b008030080000817008030080000807008030080000805008030080b0080000803008050080000803008000081d 418469839 (by decide +kernel)

private theorem block_23931_23963 : mass 23931 23963 ≤ 41741454 :=
  certify 5 23931 0x8030080d0080000803008110082b00803008070080500803008590082500803008050080700803 41741454 (by decide +kernel)

private theorem block_23963_23965 : mass 23963 23965 ≤ 0 :=
  certify 1 23963 0x81f 0 (by decide +kernel)

private theorem bound_23483_23867 : mass 23483 23867 ≤ 1732064463 :=
  append (by decide) (by decide) block_23483_23739 block_23739_23867

private theorem bound_23227_23867 : mass 23227 23867 ≤ 2631593170 :=
  append (by decide) (by decide) block_23227_23483 bound_23483_23867

private theorem bound_23931_23965 : mass 23931 23965 ≤ 41741454 :=
  append (by decide) (by decide) block_23931_23963 block_23963_23965

private theorem bound_23867_23965 : mass 23867 23965 ≤ 460211293 :=
  append (by decide) (by decide) block_23867_23931 bound_23931_23965

theorem cell_23227_23965 : mass 23227 23965 ≤ 3091804463 :=
  append (by decide) (by decide) bound_23227_23867 bound_23867_23965

private theorem block_23965_24221 : mass 23965 24221 ≤ 1245725924 :=
  certify 8 23965 0x8030083d00805008030080b0082b008030080500800008030080700800008030080d0081100803008130080500803008000080000803008050081700803008000080b00803008490082500803008070080500803008000081300803008050080700803008650080000803008000083b00803008170080500803008000085900803008050080000803008000080000803008000080700803008000080500803008000080d008030080500800008030080b0080000803008070080000803008290080500803008000080700803008050084300803008000088b00803008000081d008030080d00805008030080700800008030080500800008030080000807008030080b0080d008030080000805008030080000867008030080500800008030080700811008030081d0080000803008000080500803008000080b0080300805 1245725924 (by decide +kernel)

private theorem block_24221_24477 : mass 24221 24477 ≤ 903314702 :=
  certify 8 24221 0x8050080000803008000082b00803008110083d00803008250080500803008070081700803008050080000803008000080700803008350080b008030080d0080500803008000080000803008050080000803008070080000803008170080d008030081f0080500803008000081d008030080500825008030080000813008030080000800008030080700805008030081100800008030080500807008030080d00861008030080b00865008030080000805008030081d0080000803008050080d008030085300800008030082900807008030086d0080500803008130080b008030080500811008030086b00895008030080700800008030080b00805008030080d0080700803008050081300803008110087f008030084f0080000803008000080500803008070080000803008050080b008030080000807008030080000835 903314702 (by decide +kernel)

private theorem block_24477_24605 : mass 24477 24605 ≤ 407618258 :=
  certify 7 24477 0x8030084900811008030080500800008030084300817008030080d0082f00803008070080500803008000084f00803008050080700803008290080d008030082b00800008030080000805008030080b00835008030080500800008030081300800008030088900807008030080000805008030087f0080000803008050086b00803008000080b008030080700813008030082f0080500803008000080700803 407618258 (by decide +kernel)

private theorem block_24605_24669 : mass 24605 24669 ≤ 162397064 :=
  certify 6 24605 0x81100805008030080700800008030080500859008030089d0080700803008130082900803008470080500803008000080b008030080500800008030080700867008030089700800008030080b00805 162397064 (by decide +kernel)

private theorem block_24669_24701 : mass 24669 24701 ≤ 202562035 :=
  certify 5 24669 0x8030080000805008030080000807008030080500800008030081700800008030080b0080000803 202562035 (by decide +kernel)

private theorem block_24701_24717 : mass 24701 24717 ≤ 40471084 :=
  certify 4 24701 0x8050080d00803008000081f008030080700811 40471084 (by decide +kernel)

private theorem block_24717_24725 : mass 24717 24725 ≤ 0 :=
  certify 3 24717 0x8030083b0081300803 0 (by decide +kernel)

private theorem block_24725_24727 : mass 24725 24727 ≤ 0 :=
  certify 1 24725 0x805 0 (by decide +kernel)

private theorem bound_23965_24477 : mass 23965 24477 ≤ 2149040626 :=
  append (by decide) (by decide) block_23965_24221 block_24221_24477

private theorem bound_24477_24669 : mass 24477 24669 ≤ 570015322 :=
  append (by decide) (by decide) block_24477_24605 block_24605_24669

private theorem bound_23965_24669 : mass 23965 24669 ≤ 2719055948 :=
  append (by decide) (by decide) bound_23965_24477 bound_24477_24669

private theorem bound_24669_24717 : mass 24669 24717 ≤ 243033119 :=
  append (by decide) (by decide) block_24669_24701 block_24701_24717

private theorem bound_24717_24727 : mass 24717 24727 ≤ 0 :=
  append (by decide) (by decide) block_24717_24725 block_24725_24727

private theorem bound_24669_24727 : mass 24669 24727 ≤ 243033119 :=
  append (by decide) (by decide) bound_24669_24717 bound_24717_24727

theorem cell_23965_24727 : mass 23965 24727 ≤ 2962089067 :=
  append (by decide) (by decide) bound_23965_24669 bound_24669_24727

private theorem block_24727_24983 : mass 24727 24983 ≤ 1005422666 :=
  certify 8 24727 0x8030080000800008030080d00800008030080000805008030086d0080b008030080500800008030083d0080d008030080000807008030080b00805008030086b0086100803008050080000803008000080000803008070081d00803008000080500803008250080700803008050080b00803008000082900803008950088b00803008000080500803008070080d008030080500817008030080000807008030081d0080000803008000080500803008000083b00803008050081300803008070080b008030086700800008030080d00805008030082b0080000803008050081100803008000088900803008000080d00803008070080500803008000084700803008050080700803008110080000803008000080b00803008130080500803008350080000803008050086d008030080b0081d008030080000807008030084f 1005422666 (by decide +kernel)

private theorem block_24983_25239 : mass 24983 25239 ≤ 915623249 :=
  certify 8 24983 0x8000080500803008170080000803008050080b008030080000897008030081300811008030080700805008030080b0087100803008050080700803008000085900803008000080d008030081100805008030080000800008030080500800008030088b0080b008030080000807008030080000805008030081f00817008030080500829008030080d0080000803008070080000803008000080500803008000080700803008050080d00803008130080000803008170080b00803008000080500803008070081f008030080500800008030080b00807008030084700813008030080000805008030080d0082500803008050084f008030080700800008030080000800008030081d0080500803008830087f008030080500800008030085900811008030080b00817008030080700805008030084300800008030080500807 915623249 (by decide +kernel)

private theorem block_25239_25495 : mass 25239 25495 ≤ 1025018115 :=
  certify 8 25239 0x80d00803008470080700803008110085300803008490080500803008000080000803008050080000803008070080000803008000081f008030080000805008030080d0080000803008050081d008030083b0082f00803008000080b008030080700805008030080000800008030080500807008030080b0086d008030084300800008030083500805008030081100829008030080500800008030081700800008030080d0080700803008000080500803008650080000803008050080000803008000080d00803008070084900803008130080500803008000080700803008050081100803008000080000803008000080000803008290080500803008070080b008030080500883008030081100807008030087f00825008030080b0080500803008000080d00803008050080000803008070080000803008000082b00803 1025018115 (by decide +kernel)

private theorem block_25495_25511 : mass 25495 25511 ≤ 0 :=
  certify 4 25495 0x803008170080500803008070082b0080300805 0 (by decide +kernel)

private theorem block_25511_25513 : mass 25511 25513 ≤ 0 :=
  certify 1 25511 0x861 0 (by decide +kernel)

private theorem bound_24727_25239 : mass 24727 25239 ≤ 1921045915 :=
  append (by decide) (by decide) block_24727_24983 block_24983_25239

private theorem bound_25495_25513 : mass 25495 25513 ≤ 0 :=
  append (by decide) (by decide) block_25495_25511 block_25511_25513

private theorem bound_25239_25513 : mass 25239 25513 ≤ 1025018115 :=
  append (by decide) (by decide) block_25239_25495 bound_25495_25513

theorem cell_24727_25513 : mass 24727 25513 ≤ 2946064030 :=
  append (by decide) (by decide) bound_24727_25239 bound_25239_25513

private theorem block_25513_25769 : mass 25513 25769 ≤ 1052911661 :=
  certify 8 25513 0x803008050080000803008000082b00803008070080b008030080000805008030080000807008030080500800008030080b0080d008030081d0081100803008000080500803008070082f008030080500800008030081f00807008030080000817008030081100805008030083d00800008030080500800008030080700800008030080b0084300803008000080500803008710080d00803008050080000803008000081f00803008000081300803008070080500803008000080b00803008050080700803008000081d008030080000800008030080b00805008030089d00800008030080500800008030080000800008030086b0080700803008250080500803008000083d00803008050080b008030081d0083b008030080700800008030080000805008030080b00807008030080500800008030080d00811008030081f 1052911661 (by decide +kernel)

private theorem block_25769_26025 : mass 25769 26025 ≤ 1003618830 :=
  certify 8 25769 0x8350080000803008000080500803008130081f008030080500800008030080000800008030080b00807008030080d0080500803008000085300803008050081300803008000081700803008070080d008030086500805008030080000807008030080500800008030080000825008030080000800008030080b00805008030080700800008030080500800008030080d0080700803008000083b00803008130080500803008110080000803008050080b008030080700871008030080000829008030080000805008030080b00813008030080500867008030080000800008030082b00800008030080700805008030080d0081700803008050080700803008000080b00803008530083500803008830080500803008000080000803008050080000803008110086b008030081300807008030089500805008030080000849 1003618830 (by decide +kernel)

private theorem block_26025_26281 : mass 26025 26281 ≤ 955522852 :=
  certify 8 26025 0x80b00803008050080d008030086d00800008030080000800008030080700805008030080000800008030080500807008030081300800008030082500811008030080000805008030080d0089d00803008050080b008030080000849008030080000807008030081100805008030080b00800008030080500800008030082f00800008030080700800008030088900805008030080000807008030080500800008030084f0080b008030080d00800008030083b00805008030080700811008030080500897008030080000807008030080000800008030080000805008030082b0080000803008050086100803008070081300803008000080b008030085900805008030081d00883008030080500843008030080b0084700803008000086d00803008070080500803008000080d00803008050080700803008000081100803 955522852 (by decide +kernel)

private theorem block_26281_26313 : mass 26281 26313 ≤ 114069896 :=
  certify 5 26281 0x8530080000803008050081d00803008070080000803008000083d0080300861008050080300829 114069896 (by decide +kernel)

private theorem block_26313_26321 : mass 26313 26321 ≤ 37998253 :=
  certify 3 26313 0x803008000080500803 37998253 (by decide +kernel)

private theorem block_26321_26323 : mass 26321 26323 ≤ 37992478 :=
  certify 1 26321 0x800 37992478 (by decide +kernel)

private theorem block_26323_26324 : mass 26323 26324 ≤ 0 :=
  certify 0 26323 0xb 0 (by decide +kernel)

private theorem bound_25769_26281 : mass 25769 26281 ≤ 1959141682 :=
  append (by decide) (by decide) block_25769_26025 block_26025_26281

private theorem bound_25513_26281 : mass 25513 26281 ≤ 3012053343 :=
  append (by decide) (by decide) block_25513_25769 bound_25769_26281

private theorem bound_26281_26321 : mass 26281 26321 ≤ 152068149 :=
  append (by decide) (by decide) block_26281_26313 block_26313_26321

private theorem bound_26321_26324 : mass 26321 26324 ≤ 37992478 :=
  append (by decide) (by decide) block_26321_26323 block_26323_26324

private theorem bound_26281_26324 : mass 26281 26324 ≤ 190060627 :=
  append (by decide) (by decide) bound_26281_26321 bound_26321_26324

theorem cell_25513_26324 : mass 25513 26324 ≤ 3202113970 :=
  append (by decide) (by decide) bound_25513_26281 bound_26281_26324

private theorem block_26324_26580 : mass 26324 26580 ≤ 869606899 :=
  certify 8 26324 0x1c0200c02014020000200c0228c0207c0200c02194020000200c02000020140200c0201c0222c0200c020140202c0200c020000201c0200c02034020ac0200c020a4020140200c0202c0205c0200c02014020000200c0201c020340200c02044020000200c02000020140200c020ec020000200c020140211c0200c020000202c0200c0205c0219c0200c0201c020140200c020bc020000200c020140201c0200c02000020d40200c0207c022240200c02000020140200c02000020340200c02014020000200c02074020000200c020f40201c0200c02000020140200c02044020000200c02014020000200c0202c020000200c0201c0205c0200c02034020140200c020000201c0200c02014020a40200c020ac020000200c0204c020340200c02000020140200c0201c020000200c02014020440200c021c40201c0200c02 869606899 (by decide +kernel)

private theorem block_26580_26836 : mass 26580 26836 ≤ 1010825457 :=
  certify 8 26580 0xc020000201c0200c0222c020140200c02000020340200c02014020000200c020440202c0200c0201c020000200c021fc020140200c021240201c0200c02014020000200c020f4020000200c020a40204c0200c02034020140200c0201c020000200c020140207c0200c0205c0201c0200c020bc0202c0200c02000020140200c02000020000200c02014020000200c0201c020000200c02000020000200c02044020140200c02000020000200c02014020000200c02034020000200c02000020000200c0201c020140200c02254020000200c020140201c0200c020d40204c0200c0202c020740200c02000020140200c02000020440200c02014020000200c0207c020000200c0213c0201c0200c020ac020140200c020340202c0200c02014020940200c0210c020000200c0201c020000200c0202c020140200c0204c02 1010825457 (by decide +kernel)

private theorem block_26836_27092 : mass 26836 27092 ≤ 1038408220 :=
  certify 8 26836 0x219c0200c020140201c0200c02034020000200c020000202c0200c02000020140200c02000020000200c02014020340200c0202c020440200c020000201c0200c0204c020140200c020000225c0200c02014020f40200c020a4020000200c0201c020000200c021c4020140200c020340201c0200c02014020000200c02224020000200c0202c020000200c020d4020140200c0201c022540200c02014020ec0200c020000201c0200c02000020000200c02000020140200c020740202c0200c020140205c0200c0201c020000200c02034020000200c0202c020140200c020440211c0200c02014020000200c02094020340200c02000020000200c0201c020140200c02000020000200c020140201c0200c021840210c0200c02000020000200c021ac020140200c0202c020000200c02014020440200c02000020bc02 1038408220 (by decide +kernel)

private theorem block_27092_27156 : mass 27092 27156 ≤ 184380799 :=
  certify 6 27092 0x140200c0204c020440200c02014020000200c0201c0202c0200c020ac020340200c02000020140200c02094020bc0200c020140204c0200c02000020000200c02000020a40200c0201c020140200c02 184380799 (by decide +kernel)

private theorem block_27156_27160 : mass 27156 27160 ≤ 0 :=
  certify 2 27156 0xc0203402 0 (by decide +kernel)

private theorem bound_26324_26836 : mass 26324 26836 ≤ 1880432356 :=
  append (by decide) (by decide) block_26324_26580 block_26580_26836

private theorem bound_27092_27160 : mass 27092 27160 ≤ 184380799 :=
  append (by decide) (by decide) block_27092_27156 block_27156_27160

private theorem bound_26836_27160 : mass 26836 27160 ≤ 1222789019 :=
  append (by decide) (by decide) block_26836_27092 bound_27092_27160

theorem cell_26324_27160 : mass 26324 27160 ≤ 3103221375 :=
  append (by decide) (by decide) bound_26324_26836 bound_26836_27160

private theorem block_27160_27416 : mass 27160 27416 ≤ 732890177 :=
  certify 8 27160 0x140213c0200c02000020000200c0210c0202c0200c02000020140200c0201c020f40200c020140222c0200c0202c0201c0200c0207c021940200c02000020140200c02000021b40200c02014020440200c0201c0205c0200c020940204c0200c02000020140200c0225c020000200c02014021640200c02044020ec0200c0202c0207c0200c0201c020140200c0205c020000200c020140201c0200c02074020340200c02000020000200c02000020140200c020000202c0200c02014022240200c02000021840200c020000201c0200c0202c020140200c02000020000200c02014021c40200c021240204c0200c0201c0228c0200c02044020140200c020000201c0200c020140202c0200c020ec020000200c0211c020000200c0207c020140200c0201c020000200c02014020740200c021940201c0200c0205c0227402 732890177 (by decide +kernel)

private theorem block_27416_27672 : mass 27416 27672 ≤ 762760552 :=
  certify 8 27416 0x1c0200c02124020140200c0222c020440200c02014020000200c020ac020000200c0201c0220c0200c02074020140200c020000201c0200c020140205c0200c0211c020000200c020d4020000200c0204c020140200c0201c0202c0200c02014020a40200c020bc0201c0200c02000020000200c0202c020140200c0213c0204c0200c02014020ac0200c0201c020440200c020ec020000200c02034020140200c02000020000200c020140202c0200c02000020000200c02044020340200c0201c020140200c0202c020000200c020140201c0200c021ac0207c0200c0204c020940200c02000020140200c02000020000200c020140214c0200c020340202c0200c020740201c0200c02000020140200c02184020000200c02014020340200c0205c020000200c0201c020000200c02000020140200c020440201c0200c02 762760552 (by decide +kernel)

private theorem block_27672_27928 : mass 27672 27928 ≤ 1079585980 :=
  certify 8 27672 0xc020140201c0200c02000020000200c0219c020340200c0202c020140200c020000205c0200c02014020000200c0229c0213c0200c020000201c0200c020f4020140200c020bc020740200c020140202c0200c02034021640200c0201c020000200c02000020140200c0202c0201c0200c02014020340200c02044020000200c02000020ac0200c02000020140200c0201c020000200c02014020000200c020000201c0200c02000020000200c02094020140200c02034020000200c02014020000200c0201c020000200c02000020440200c020a4020140200c02000020000200c02014020000200c02000020000200c020000202c0200c0201c020140200c0204c020d40200c020140201c0200c0202c0219c0200c02034020000200c02000020140200c02000020000200c020140204c0200c02164020340200c0200002 1079585980 (by decide +kernel)

private theorem block_27928_27992 : mass 27928 27992 ≤ 250389702 :=
  certify 6 27928 0x5c020340200c02014020000200c0201c021940200c0202c0214c0200c02000020140200c02000021240200c02014020000200c0204c020000200c02000020000200c0201c020140200c020440202c02 250389702 (by decide +kernel)

private theorem block_27992_28008 : mass 27992 28008 ≤ 71431124 :=
  certify 4 27992 0x1c0200c020a4020000200c02000020140200c02 71431124 (by decide +kernel)

private theorem block_28008_28016 : mass 28008 28016 ≤ 0 :=
  certify 3 28008 0x14021b40200c0209402 0 (by decide +kernel)

private theorem block_28016_28020 : mass 28016 28020 ≤ 35690068 :=
  certify 2 28016 0x200c02 35690068 (by decide +kernel)

private theorem block_28020_28022 : mass 28020 28022 ≤ 0 :=
  certify 1 28020 0x1c02 0 (by decide +kernel)

private theorem block_28022_28023 : mass 28022 28023 ≤ 0 :=
  certify 0 28022 0x2 0 (by decide +kernel)

private theorem bound_27160_27672 : mass 27160 27672 ≤ 1495650729 :=
  append (by decide) (by decide) block_27160_27416 block_27416_27672

private theorem bound_27672_27992 : mass 27672 27992 ≤ 1329975682 :=
  append (by decide) (by decide) block_27672_27928 block_27928_27992

private theorem bound_27160_27992 : mass 27160 27992 ≤ 2825626411 :=
  append (by decide) (by decide) bound_27160_27672 bound_27672_27992

private theorem bound_27992_28016 : mass 27992 28016 ≤ 71431124 :=
  append (by decide) (by decide) block_27992_28008 block_28008_28016

private theorem bound_28020_28023 : mass 28020 28023 ≤ 0 :=
  append (by decide) (by decide) block_28020_28022 block_28022_28023

private theorem bound_28016_28023 : mass 28016 28023 ≤ 35690068 :=
  append (by decide) (by decide) block_28016_28020 bound_28020_28023

private theorem bound_27992_28023 : mass 27992 28023 ≤ 107121192 :=
  append (by decide) (by decide) bound_27992_28016 bound_28016_28023

theorem cell_27160_28023 : mass 27160 28023 ≤ 2932747603 :=
  append (by decide) (by decide) bound_27160_27992 bound_27992_28023

private theorem block_28023_28279 : mass 28023 28279 ≤ 746504360 :=
  certify 8 28023 0x800008030080700811008030081700805008030083b00807008030080500813008030080d0082f008030083d0081f008030080b0080500803008070080000803008050080d0080300800008070080300859008000080300843008050080300800008a300803008050080b008030080700847008030080000800008030081300805008030080b00811008030080500800008030081d00825008030082f00800008030080700805008030086b0081300803008050080700803008170080b00803008000083d008030081f0080500803008000080000803008050089d008030080000800008030080d0080700803008000080500803008000082b00803008050084300803008000080d00803008070080b00803008000080500803008000080700803008050081d008030080b0081700803008110080000803008000080500803 746504360 (by decide +kernel)

private theorem block_28279_28535 : mass 28279 28535 ≤ 845205521 :=
  certify 8 28279 0x803008670082f00803008050080b008030081300800008030080000807008030081d00805008030080b00800008030080500800008030081f0083d00803008070081300803008000080500803008470080700803008050080000803008950080b008030082500817008030080000805008030080700800008030080500800008030080000807008030082b00861008030089d0080500803008000080000803008050080000803008070084900803008000080b00803008000080500803008650080d008030080500811008030080b0081300803008710084f00803008070080500803008000080000803008050080700803008110082b008030081d00829008030080d00805008030087f00800008030080500817008030080000800008030080b008070080300800008050080300813008000080300805008000080300800 845205521 (by decide +kernel)

private theorem block_28535_28791 : mass 28535 28791 ≤ 1151940953 :=
  certify 8 28535 0x8000080b008030086b0081100803008070080500803008000080d00803008050080700803008000089500803008000080000803008110080500803008290081d00803008050083b008030080000817008030080000807008030080d00805008030080000813008030080500800008030080b0080000803008070080d00803008000080500803008170080700803008050083500803008000086d008030080000800008030080000805008030080700800008030080500800008030080d00807008030080b0080000803008000080500803008000080000803008050080d00803008070080000803008000082500803008000080500803008000080b008030080500865008030080000811008030080000800008030080700805008030080d00800008030080500807008030080000800008030081100800008030080000805 1151940953 (by decide +kernel)

private theorem block_28791_28855 : mass 28791 28855 ≤ 208200875 :=
  certify 6 28791 0x80b008030081100807008030080000897008030080000805008030080b0087f00803008050081300803008070080000803008000082f00803008000080500803008530081f00803008050080000803 208200875 (by decide +kernel)

private theorem block_28855_28887 : mass 28855 28887 ≤ 138556940 :=
  certify 5 28855 0x80500811008030080000843008030080d008000080300800008050080300807008000080300805 138556940 (by decide +kernel)

private theorem block_28887_28903 : mass 28887 28903 ≤ 34600879 :=
  certify 4 28887 0x800008030080b0080500803008a70080700803 34600879 (by decide +kernel)

private theorem block_28903_28911 : mass 28903 28911 ≤ 34591304 :=
  certify 3 28903 0x800008890080300807 34591304 (by decide +kernel)

private theorem block_28911_28913 : mass 28911 28913 ≤ 0 :=
  certify 1 28911 0x803 0 (by decide +kernel)

private theorem block_28913_28914 : mass 28913 28914 ≤ 0 :=
  certify 0 28913 0x1d 0 (by decide +kernel)

private theorem bound_28023_28535 : mass 28023 28535 ≤ 1591709881 :=
  append (by decide) (by decide) block_28023_28279 block_28279_28535

private theorem bound_28535_28855 : mass 28535 28855 ≤ 1360141828 :=
  append (by decide) (by decide) block_28535_28791 block_28791_28855

private theorem bound_28023_28855 : mass 28023 28855 ≤ 2951851709 :=
  append (by decide) (by decide) bound_28023_28535 bound_28535_28855

private theorem bound_28855_28903 : mass 28855 28903 ≤ 173157819 :=
  append (by decide) (by decide) block_28855_28887 block_28887_28903

private theorem bound_28911_28914 : mass 28911 28914 ≤ 0 :=
  append (by decide) (by decide) block_28911_28913 block_28913_28914

private theorem bound_28903_28914 : mass 28903 28914 ≤ 34591304 :=
  append (by decide) (by decide) block_28903_28911 bound_28911_28914

private theorem bound_28855_28914 : mass 28855 28914 ≤ 207749123 :=
  append (by decide) (by decide) bound_28855_28903 bound_28903_28914

theorem cell_28023_28914 : mass 28023 28914 ≤ 3159600832 :=
  append (by decide) (by decide) bound_28023_28855 bound_28855_28914

private theorem block_28914_29170 : mass 28914 29170 ≤ 791818631 :=
  certify 8 28914 0xc02000020140200c0202c020340200c02014020000200c0219c020000200c0225c0201c0200c02000020140200c02000020000200c02014020000200c020940202c0200c0201c020ac0200c02034020140200c020000201c0200c02014020bc0200c0204c020440200c021fc020340200c02000020140200c0201c020a40200c02014020000200c020000201c0200c020440202c0200c0207c020140200c021c40211c0200c02014020000200c0201c020000200c02000020000200c02000020140200c0210c020000200c02014020340200c020bc021ac0200c0213c020d40200c0201c020140200c02124020000200c020140201c0200c020ec0214c0200c0202c020000200c0205c020140200c02034020000200c020140219c0200c020ac0204c0200c020000201c0200c02000020140200c020000202c0200c0201402 791818631 (by decide +kernel)

private theorem block_29170_29426 : mass 29170 29426 ≤ 921537469 :=
  certify 8 29170 0x14020000200c020340205c0200c0210c020000200c0201c020140200c02000020000200c020140201c0200c02000020000200c020000202c0200c02074020140200c0205c020ac0200c02014020000200c0202c0207c0200c022540201c0200c02000020140200c02034020000200c02014020000200c0222c020000200c0201c021b40200c0204c020140200c020000201c0200c02014020000200c0214c020000200c0202c020440200c02000020140200c0201c0204c0200c02014021240200c020000201c0200c02034020740200c02044020140200c020000202c0200c02014020000200c0201c020340200c0205c020000200c0202c020140200c02000020f40200c020140220c0200c02000020000200c0204c020000200c0201c020140200c02000020440200c020140201c0200c020000228c0200c020000207c02 921537469 (by decide +kernel)

private theorem block_29426_29682 : mass 29426 29682 ≤ 778167230 :=
  certify 8 29426 0x10c0200c020ec020140200c02000020000200c02014020000200c0201c020bc0200c02034022540200c0205c020140200c02000021ac0200c02014020000200c02000020340200c0202c0204c0200c0201c020140200c02000020740200c020140201c0200c02000020440200c02194021fc0200c02000020140200c020000202c0200c02014020000200c02000020000200c020440201c0200c0202c020140200c02074020340200c020140207c0200c021b4020000200c0201c020000200c02000020140200c020d40201c0200c020140202c0200c0205c0204c0200c0228c020000200c02034020140200c0201c020940200c02014020000200c020a40201c0200c02000020340200c0213c020140200c02044021640200c02014020000200c0201c0202c0200c02000020ec0200c02000020140200c0204c020000200c02 778167230 (by decide +kernel)

private theorem block_29682_29810 : mass 29682 29810 ≤ 302545157 :=
  certify 7 29682 0x34020a40200c02000020440200c0214c020140200c0207c020000200c02014020340200c021840202c0200c0204c0201c0200c02044020140200c02000020000200c02014020000200c0211c0225c0200c0201c020000200c0220c020140200c020340201c0200c02014020000200c021c4020000200c020ac0202c0200c020f4020140200c0201c020440200c020140205c0200c0202c0201c0200c0200002 302545157 (by decide +kernel)

private theorem block_29810_29826 : mass 29810 29826 ≤ 33535666 :=
  certify 4 29810 0x140200c0202c020000200c020140201c0200c02 33535666 (by decide +kernel)

private theorem block_29826_29830 : mass 29826 29830 ≤ 0 :=
  certify 2 29826 0xc0201c02 0 (by decide +kernel)

private theorem block_29830_29832 : mass 29830 29832 ≤ 0 :=
  certify 1 29830 0x5c02 0 (by decide +kernel)

private theorem block_29832_29833 : mass 29832 29833 ≤ 0 :=
  certify 0 29832 0x2 0 (by decide +kernel)

private theorem bound_28914_29426 : mass 28914 29426 ≤ 1713356100 :=
  append (by decide) (by decide) block_28914_29170 block_29170_29426

private theorem bound_29426_29810 : mass 29426 29810 ≤ 1080712387 :=
  append (by decide) (by decide) block_29426_29682 block_29682_29810

private theorem bound_28914_29810 : mass 28914 29810 ≤ 2794068487 :=
  append (by decide) (by decide) bound_28914_29426 bound_29426_29810

private theorem bound_29810_29830 : mass 29810 29830 ≤ 33535666 :=
  append (by decide) (by decide) block_29810_29826 block_29826_29830

private theorem bound_29830_29833 : mass 29830 29833 ≤ 0 :=
  append (by decide) (by decide) block_29830_29832 block_29832_29833

private theorem bound_29810_29833 : mass 29810 29833 ≤ 33535666 :=
  append (by decide) (by decide) bound_29810_29830 bound_29830_29833

theorem cell_28914_29833 : mass 28914 29833 ≤ 2827604153 :=
  append (by decide) (by decide) bound_28914_29810 bound_29810_29833

private theorem block_29833_30089 : mass 29833 30089 ≤ 701388310 :=
  certify 8 29833 0x8030080500843008030080700813008030081100800008030086b00805008030081700800008030080500829008030089700800008030080d0080b008030080700805008030083b00800008030080500807008030080b0080d00803008000080000803008250080500803008130088300803008050085900803008000089d008030080000807008030081f0080500803008110081700803008050081300803008000081d00803008070083d008030080000805008030084f0080700803008050082500803008ad0080000803008170080000803008000080500803008070080b008030080500811008030081d0080700803008a700847008030080b0080500803008000080000803008050080000803008070080000803008000080d00803008490080500803008000081300803008050080b0080300835008000080300800 701388310 (by decide +kernel)

private theorem block_30089_30345 : mass 30089 30345 ≤ 960215609 :=
  certify 8 30089 0x8130080000803008170080500803008070080d008030080500800008030080000807008030080000811008030080000805008030089d0082900803008050080000803008070081f008030080b0086b008030080d0080500803008000080000803008050083500803008000084f00803008000080d00803008070080500803008000080b0080300805008070080300813008a700803008000082f008030080b00805008030080000811008030080500800008030080d00800008030086d0080700803008000080500803008000086700803008050080b008030080000861008030080700800008030083500805008030080b0080700803008050082b00803008000080000803008000081d008030082f0080500803008070080000803008050080000803008000080700803008000081f008030080000805008030080000800 960215609 (by decide +kernel)

private theorem block_30345_30601 : mass 30345 30601 ≤ 721795042 :=
  certify 8 30345 0x825008030080500800008030080d0084900803008070083500803008000080500803008130080700803008050080d008030080000800008030080000889008030080b00805008030080700800008030080500813008030080000807008030088300817008030080000805008030080d0080000803008050080b008030080700800008030080000800008030082b00805008030080b0081d00803008050081f008030080000800008030082900853008030080700805008030082500800008030080500807008030083d0080b008030080d00800008030080000805008030081d00813008030080500811008030082f0080d00803008000080700803008710080500803008000080000803008050081700803008110082500803008070080b00803008000080500803008610080700803008050087f008030080b0080000803 721795042 (by decide +kernel)

private theorem block_30601_30729 : mass 30601 30729 ≤ 423766419 :=
  certify 7 30601 0x80000805008030081f0080d00803008050080000803008070080000803008000080b008030080000805008030082f0080000803008050083d008030080b0080000803008250080000803008070080500803008000081700803008050080700803008000081300803008000080d00803008000080500803008000086d008030080500871008030084300811008030080b00807008030087f008050080300847 423766419 (by decide +kernel)

private theorem block_30729_30761 : mass 30729 30761 ≤ 32512924 :=
  certify 5 30729 0x8030080000805008030080700861008030080500847008030083b0080700803008490084f00803 32512924 (by decide +kernel)

private theorem block_30761_30777 : mass 30761 30777 ≤ 65002603 :=
  certify 4 30761 0x80500800008030081d0080b008030080000813 65002603 (by decide +kernel)

private theorem block_30777_30781 : mass 30777 30781 ≤ 0 :=
  certify 2 30777 0x80700803 0 (by decide +kernel)

private theorem bound_30089_30601 : mass 30089 30601 ≤ 1682010651 :=
  append (by decide) (by decide) block_30089_30345 block_30345_30601

private theorem bound_29833_30601 : mass 29833 30601 ≤ 2383398961 :=
  append (by decide) (by decide) block_29833_30089 bound_30089_30601

private theorem bound_30601_30761 : mass 30601 30761 ≤ 456279343 :=
  append (by decide) (by decide) block_30601_30729 block_30729_30761

private theorem bound_30761_30781 : mass 30761 30781 ≤ 65002603 :=
  append (by decide) (by decide) block_30761_30777 block_30777_30781

private theorem bound_30601_30781 : mass 30601 30781 ≤ 521281946 :=
  append (by decide) (by decide) bound_30601_30761 bound_30761_30781

theorem cell_29833_30781 : mass 29833 30781 ≤ 2904680907 :=
  append (by decide) (by decide) bound_29833_30601 bound_30601_30781

private theorem block_30781_31037 : mass 30781 31037 ≤ 809106699 :=
  certify 8 30781 0x8030080000807008030081300805008030084300800008030080500800008030080b0086500803008070081d008030088b00805008030081100807008030080500800008030080d00800008030082f0080000803008ad0080500803008070085300803008050080d008030080000807008030080b0080000803008000080500803008000089d00803008050081100803008070082b008030081300800008030081f00805008030080d0080b00803008050080000803008110084300803008590080000803008070080500803008000080000803008050080700803008000083b008030080000800008030086d0080500803008000080000803008050080b00803008000081d008030080d00807008030080000805008030080b0080000803008050080000803008130080d0080300807008290080300811008050080300800 809106699 (by decide +kernel)

private theorem block_31037_31293 : mass 31037 31293 ≤ 962446398 :=
  certify 8 31037 0x80d00843008030080500807008030081f00800008030080b00800008030080000805008030082b00800008030080500800008030080000800008030089d0080700803008000080500803008000080b008030080500800008030080000813008030080700817008030080b0080500803008290080700803008050080000803008000080d00803008000080000803008000080500803008070084700803008050080b008030080000807008030080000800008030080000805008030080b008000080300805008a3008030080700811008030080000800008030081d0080500803008350080d00803008050081300803008890080b00803008110080000803008070080500803008000080000803008050080700803008000082f008030080000859008030080d0080500803008000083d008030080500825008030080000829 962446398 (by decide +kernel)

private theorem block_31293_31549 : mass 31293 31549 ≤ 731813418 :=
  certify 8 31293 0x800008030080000800008030080b0080500803008000082900803008050081d008030082b0080000803008000080000803008070080500803008110080d008030080500807008030080000817008030081300800008030080000805008030080b0080000803008050084900803008a300853008030084700807008030080d0080500803008170089500803008050081100803008350080b00803008070080d00803008590080500803008650080700803008050081f008030081100800008030080000800008030080000805008030080700800008030080500889008030080d00807008030084f0080b008030080000805008030086b0081700803008050080d0080300807008000080300800008110080300800008050080300800008000080300805008ad00803008830080000803008170087100803008070080500803 731813418 (by decide +kernel)

private theorem block_31549_31677 : mass 31549 31677 ≤ 347864526 :=
  certify 7 31549 0x80500813008030080b00800008030080000807008030080000805008030081f00800008030080500800008030081d0081100803008070082f008030080000805008030086700807008030080500865008030084900800008030080b0080000803008130080500803008070081f00803008050080000803008170080700803008000088300803008000080500803008250080b00803008050088b0080300807 347864526 (by decide +kernel)

private theorem block_31677_31741 : mass 31677 31741 ≤ 189188954 :=
  certify 6 31677 0x81100803008050080d00803008000080000803008000080000803008070080500803008130082500803008050080700803008000081d00803008290080b008030080000805008030080d0084f00803 189188954 (by decide +kernel)

private theorem block_31741_31757 : mass 31741 31757 ≤ 63000066 :=
  certify 4 31741 0x80300871008000080300835008050080300800 63000066 (by decide +kernel)

private theorem block_31757_31759 : mass 31757 31759 ≤ 0 :=
  certify 1 31757 0x80b 0 (by decide +kernel)

private theorem bound_31037_31549 : mass 31037 31549 ≤ 1694259816 :=
  append (by decide) (by decide) block_31037_31293 block_31293_31549

private theorem bound_30781_31549 : mass 30781 31549 ≤ 2503366515 :=
  append (by decide) (by decide) block_30781_31037 bound_31037_31549

private theorem bound_31549_31741 : mass 31549 31741 ≤ 537053480 :=
  append (by decide) (by decide) block_31549_31677 block_31677_31741

private theorem bound_31741_31759 : mass 31741 31759 ≤ 63000066 :=
  append (by decide) (by decide) block_31741_31757 block_31757_31759

private theorem bound_31549_31759 : mass 31549 31759 ≤ 600053546 :=
  append (by decide) (by decide) bound_31549_31741 bound_31741_31759

theorem cell_30781_31759 : mass 30781 31759 ≤ 3103420061 :=
  append (by decide) (by decide) bound_30781_31549 bound_31549_31759

private theorem block_31759_32015 : mass 31759 32015 ≤ 595777153 :=
  certify 8 31759 0x8030080700800008030080500800008030080b00807008030080d00800008030081d0080500803008000087100803008050080000803008070080d00803008000081f00803008000080500803008590082b00803008050081100803008130086d008030080b0082500803008070080500803008890083b008030080500807008030081100800008030083d0081300803008a70080500803008000080b00803008050080000803008470087f008030080000807008030080b00805008030089700800008030080500835008030080000800008030080700811008030080d00805008030088b0080700803008050080b008030082f00800008030081d0080d00803008110080500803008070080000803008050080000803008530080700803008250083d008030082b008050080300800008000080300805008170080300807 595777153 (by decide +kernel)

private theorem block_32015_32271 : mass 32015 32271 ≤ 840085868 :=
  certify 8 32015 0x817008290080300807008000080300800008050080300800008070080300805008130080300867008000080300800008a7008030080d0080500803008070080b008030080500800008030081f0080700803008000080d008030080b00805008030080000800008030080500800008030080700817008030080000835008030081300805008030081d0080000803008050080b008030080d00811008030080000800008030080700805008030080b008130080300805008070080300800008000080300811008a3008030086100805008030082f0080000803008050084300803008000080b008030080000807008030080000805008030080d0080000803008050080000803008000080000803008070080000803008490080500803008b300807008030080500867008030080000800008030081f0080b008030086500805 840085868 (by decide +kernel)

private theorem block_32271_32527 : mass 32271 32527 ≤ 864393589 :=
  certify 8 32271 0x80500803008110081f00803008050080d00803008130080000803008000080700803008000080500803008000083500803008050080b00803008000082f008030080700813008030080000805008030080b0080700803008050081100803008250084700803008000080000803008a3008050080300807008000080300805008000080300811008070080300800008000080300817008050080300800008b300803008050081d00803008070088b008030080d0080000803008000080500803008000080000803008050080000803008000080d00803008000080b008030080700805008030080000849008030080500807008030080b00800008030080000800008030081100805008030084f00800008030080500800008030080000800008030082b0080700803008530080500803008130080d00803008050083b00803 864393589 (by decide +kernel)

private theorem block_32527_32655 : mass 32527 32655 ≤ 490977061 :=
  certify 7 32527 0x8000086700803008000080500803008070087f008030080500800008030084300807008030081100800008030080d00805008030080000800008030080500800008030080700825008030080b0080d008030080000805008030081f0080000803008050080000803008000081d008030080000800008030080700805008030082b0080b008030080500807008030080d00800008030080000800008030080b 490977061 (by decide +kernel)

private theorem block_32655_32719 : mass 32655 32719 ≤ 152889323 :=
  certify 6 32655 0x80000803008000080700803008000080500803008350081300803008050080000803008610080000803008070080b008030082900805008030082500807008030080500859008030080b0081100803 152889323 (by decide +kernel)

private theorem block_32719_32751 : mass 32719 32751 ≤ 61098566 :=
  certify 5 32719 0x8000080b00803008890081d00803008130080500803008470081700803008050082b0080300800 61098566 (by decide +kernel)

private theorem block_32751_32767 : mass 32751 32767 ≤ 0 :=
  certify 4 32751 0x80500803008b50081100803008050080700803 0 (by decide +kernel)

private theorem block_32767_32768 : mass 32767 32768 ≤ 0 :=
  certify 0 32767 0x7 0 (by decide +kernel)

private theorem bound_31759_32271 : mass 31759 32271 ≤ 1435863021 :=
  append (by decide) (by decide) block_31759_32015 block_32015_32271

private theorem bound_32271_32655 : mass 32271 32655 ≤ 1355370650 :=
  append (by decide) (by decide) block_32271_32527 block_32527_32655

private theorem bound_31759_32655 : mass 31759 32655 ≤ 2791233671 :=
  append (by decide) (by decide) bound_31759_32271 bound_32271_32655

private theorem bound_32655_32751 : mass 32655 32751 ≤ 213987889 :=
  append (by decide) (by decide) block_32655_32719 block_32719_32751

private theorem bound_32751_32768 : mass 32751 32768 ≤ 0 :=
  append (by decide) (by decide) block_32751_32767 block_32767_32768

private theorem bound_32655_32768 : mass 32655 32768 ≤ 213987889 :=
  append (by decide) (by decide) bound_32655_32751 bound_32751_32768

theorem cell_31759_32768 : mass 31759 32768 ≤ 3005221560 :=
  append (by decide) (by decide) bound_31759_32655 bound_32655_32768

private theorem block_32768_33024 : mass 32768 33024 ≤ 851189091 :=
  certify 8 32768 0x200c0201c022240200c020000202c0200c02034020140200c020f4020000200c02014020000200c0202c020000200c02000020340200c0201c020140200c02000020000200c020140201c0200c0205c020000200c0207c0214c0200c020bc020140200c02000020000200c02014020000200c020340204c0200c0202c0201c0200c02000020140200c02000020000200c02014020340200c0229c0210c0200c0201c0207c0200c02000020140200c0220c0201c0200c020140211c0200c020000205c0200c020ec020440200c0202c020140200c0201c021ac0200c02014020000200c020000201c0200c02000020000200c02044020140200c0205c020940200c020140202c0200c0201c020d40200c02000020000200c02000020140200c0202c020000200c02014020000200c02000021240200c02034020000200c02 851189091 (by decide +kernel)

private theorem block_33024_33280 : mass 33024 33280 ≤ 663998591 :=
  certify 8 33024 0xc021ac020140200c0201c020440200c02014020740200c0213c0201c0200c0202c020a40200c02000020140200c02034020ac0200c020140229c0200c0201c022540200c020000222c0200c020ec020140200c020000202c0200c02014020000200c02000021640200c0204c020000200c0201c020140200c02000020000200c020140201c0200c020a4020440200c02034020000200c0211c020140200c02000020000200c020140202c0200c0207c020340200c020440201c0200c02274020140200c0202c020000200c02014020000200c021c4020000200c0201c0213c0200c0205c020140200c020000201c0200c02014020000200c0204c0202c0200c02000020000200c020ac020140200c0201c020340200c02014020000200c020000201c0200c022b40204c0200c02000020140200c02044020000200c0201402 663998591 (by decide +kernel)

private theorem block_33280_33536 : mass 33280 33536 ≤ 838266903 :=
  certify 8 33280 0x14020000200c02000020340200c0201c020000200c0202c020140200c0205c0201c0200c02014020000200c0222c0204c0200c02000021ac0200c02000020140200c0201c020000200c020140202c0200c020000201c0200c021b4020000200c02000020140200c0202c020340200c02014020d40200c0201c020740200c0210c021940200c02000020140200c0204c0205c0200c02014020000200c020000202c0200c02000021fc0200c0201c020140200c02000022b40200c020140201c0200c02074020000200c0205c020340200c020f4020140200c02124020000200c02014020000200c02000020000200c020000201c0200c02044020140200c02000020000200c02014020bc0200c0202c020000200c0201c020000200c0204c020140200c020000201c0200c02014020340200c02000020000200c0214c0205c02 838266903 (by decide +kernel)

private theorem block_33536_33792 : mass 33536 33792 ≤ 861551351 :=
  certify 8 33536 0x200c02034020140200c0202c020440200c02014020000200c02000020000200c0204c0201c0200c02000020140200c02000020000200c02014020a40200c020000202c0200c0201c021640200c02074020140200c020000201c0200c02014020000200c02034020940200c020000210c0200c0207c020140200c0201c020ec0200c02014020340200c020000201c0200c0225c0202c0200c0220c020140200c020a4021840200c02014021240200c0201c020000200c02044020000200c02000020140200c02034020000200c02014020000200c02000020000200c020000204c0200c0201c020140200c02000020000200c020140201c0200c02000020000200c0202c020000200c02000020140200c020ec020000200c02014020000200c020940205c0200c020340201c0200c02000020140200c020440202c0200c02 861551351 (by decide +kernel)

private theorem block_33792_33808 : mass 33792 33808 ≤ 29588426 :=
  certify 4 33792 0xc020140201c0200c02124020000200c020bc02 29588426 (by decide +kernel)

private theorem block_33808_33810 : mass 33808 33810 ≤ 29577924 :=
  certify 1 33808 0x2 29577924 (by decide +kernel)

private theorem bound_33024_33536 : mass 33024 33536 ≤ 1502265494 :=
  append (by decide) (by decide) block_33024_33280 block_33280_33536

private theorem bound_32768_33536 : mass 32768 33536 ≤ 2353454585 :=
  append (by decide) (by decide) block_32768_33024 bound_33024_33536

private theorem bound_33792_33810 : mass 33792 33810 ≤ 59166350 :=
  append (by decide) (by decide) block_33792_33808 block_33808_33810

private theorem bound_33536_33810 : mass 33536 33810 ≤ 920717701 :=
  append (by decide) (by decide) block_33536_33792 bound_33792_33810

theorem cell_32768_33810 : mass 32768 33810 ≤ 3274172286 :=
  append (by decide) (by decide) bound_32768_33536 bound_33536_33810

private theorem block_33810_34066 : mass 33810 34066 ≤ 677775080 :=
  certify 8 33810 0xc0205c020000200c02000020140200c020440213c0200c02014020ec0200c02000021940200c02000020000200c0201c020140200c02034020000200c020140201c0200c0211c0207c0200c020940202c0200c02000020140200c0204c020a40200c02014020440200c0202c020f40200c020d40201c0200c02000020140200c02000020740200c020140204c0200c020440214c0200c0201c020000200c02000020140200c020000201c0200c02014020000200c021ac020340200c0202c020000200c020a4020140200c0201c021b40200c02014020000200c020000201c0200c0207c020440200c0204c020140200c020000202c0200c02014020000200c0201c020000200c02184020000200c0202c020140200c020ac020340200c020140205c0200c02000020000200c022540207c0200c0201c020140200c0200002 677775080 (by decide +kernel)

private theorem block_34066_34322 : mass 34066 34322 ≤ 701297239 :=
  certify 8 34066 0x1c020000200c02014020000200c0202c0201c0200c02000020000200c02000020140200c020d4020440200c02014020000200c0201c0225c0200c02000020ac0200c02000020140200c02000020000200c02014020000200c020740205c0200c0202c021840200c0201c020140200c02000020340200c020140201c0200c0204c020000200c02000020000200c0213c020140200c0205c0202c0200c020140207c0200c022cc020440200c020000201c0200c0202c020140200c02000020bc0200c02014021fc0200c02000020000200c0201c020340200c02000020140200c020000201c0200c020140202c0200c02000020000200c02000022540200c021b4020140200c0201c0205c0200c020140210c0200c020340201c0200c0219c021240200c02164020140200c022b4020d40200c02014020340200c0201c0202c02 701297239 (by decide +kernel)

private theorem block_34322_34578 : mass 34322 34578 ≤ 696728675 :=
  certify 8 34322 0x11c0200c0201c022d40200c02034020140200c020440201c0200c02014021b40200c02000022cc0200c02000020340200c02000020140200c0201c0202c0200c020140204c0200c020000201c0200c02000020000200c0202c020140200c02000020000200c02014020440200c0201c020000200c02000020740200c0205c020140200c02000020000200c020140202c0200c02044020000200c0220c020bc0200c0201c020140200c0202c020000200c020140201c0200c02000022b40200c02074020000200c021fc020140200c020340204c0200c02014020000200c020a40202c0200c0228c0201c0200c02224020140200c020000207c0200c02014020940200c02000020000200c0201c020000200c02044020140200c020000201c0200c02014020f40200c0205c020000200c020340202c0200c02000020140200c02 696728675 (by decide +kernel)

private theorem block_34578_34834 : mass 34578 34834 ≤ 720679167 :=
  certify 8 34578 0xc020f4020740200c02014021840200c02000020940200c0207c0201c0200c02000020140200c02034020440200c020140202c0200c0204c020ac0200c0201c020000200c0214c020140200c0202c0201c0200c02014020000200c02000020000200c0205c0204c0200c02000020140200c0201c020000200c02014020bc0200c020000201c0200c02034020000200c02254020140200c0219c020f40200c02014020000200c0201c020340200c02000021c40200c02000020140200c0213c020000200c02014020000200c02094020000200c020440202c0200c0201c020140200c02000020000200c020140201c0200c0202c0204c0200c020ec020000200c0207c020140200c02164020340200c02014020000200c020d4020000200c020000201c0200c02074020140200c02000020000200c02014020000200c0225c02 720679167 (by decide +kernel)

private theorem block_34834_34866 : mass 34834 34866 ≤ 114794090 :=
  certify 5 34834 0x140200c0211c0202c0200c020140201c0200c02000020000200c02000020000200c0202c0201402 114794090 (by decide +kernel)

private theorem block_34866_34882 : mass 34866 34882 ≤ 57349316 :=
  certify 4 34866 0xc02034020000200c020ac020000200c0201c02 57349316 (by decide +kernel)

private theorem block_34882_34884 : mass 34882 34884 ≤ 28667260 :=
  certify 1 34882 0x2 28667260 (by decide +kernel)

private theorem bound_34066_34578 : mass 34066 34578 ≤ 1398025914 :=
  append (by decide) (by decide) block_34066_34322 block_34322_34578

private theorem bound_33810_34578 : mass 33810 34578 ≤ 2075800994 :=
  append (by decide) (by decide) block_33810_34066 bound_34066_34578

private theorem bound_34578_34866 : mass 34578 34866 ≤ 835473257 :=
  append (by decide) (by decide) block_34578_34834 block_34834_34866

private theorem bound_34866_34884 : mass 34866 34884 ≤ 86016576 :=
  append (by decide) (by decide) block_34866_34882 block_34882_34884

private theorem bound_34578_34884 : mass 34578 34884 ≤ 921489833 :=
  append (by decide) (by decide) bound_34578_34866 bound_34866_34884

theorem cell_33810_34884 : mass 33810 34884 ≤ 2997290827 :=
  append (by decide) (by decide) bound_33810_34578 bound_34578_34884

private theorem block_34884_35140 : mass 34884 35140 ≤ 628068447 :=
  certify 8 34884 0xc020a4020140200c0204c020000200c020140202c0200c0201c020000200c02034020000200c02000020140200c0202c020000200c020140204c0200c02000020340200c02000020000200c0201c020140200c02044020000200c020140201c0200c020000202c0200c02000020000200c02194020140200c0210c020940200c02014020d40200c0205c020000200c020000201c0200c0204c020140200c02274020340200c02014020440200c0207c0213c0200c0201c0202c0200c020ec020140200c020000201c0200c02014020a40200c0202c021240200c02000020000200c02034020140200c0201c020000200c020140214c0200c020000201c0200c022d4020340200c020d4020140200c020bc020000200c02014020000200c0201c0210c0200c0202c020440200c02000020140200c0205c0222c0200c0201402 628068447 (by decide +kernel)

private theorem block_35140_35396 : mass 35140 35396 ≤ 652159579 :=
  certify 8 35140 0x14020000200c020ac0202c0200c020a4020000200c02044020140200c0201c021c40200c02014020000200c0204c0201c0200c020000205c0200c02034020140200c020ec020000200c02014021640200c0201c020000200c020000202c0200c02000020140200c02000020440200c02014020ac0200c0202c020bc0200c02074020000200c0201c020140200c02000020000200c020140201c0200c02034020000200c022cc020940200c02000020140200c02000021940200c02014020340200c0220c0229c0200c0202c0201c0200c02000020140200c02000020a40200c020140205c0200c02224020440200c0201c020000200c020f4020140200c020340201c0200c020140225c0200c021fc020740200c02044020000200c0202c020140200c0201c020000200c02014020000200c020000201c0200c021c40200002 652159579 (by decide +kernel)

private theorem block_35396_35652 : mass 35396 35652 ≤ 675831852 :=
  certify 8 35396 0x1c0200c020ac020140200c02074022740200c02014020340200c0202c0205c0200c0201c022cc0200c02000020140200c022540201c0200c02014020000200c02184020000200c02000020000200c0204c020140200c0201c020bc0200c02014020000200c020000201c0200c0202c020ac0200c0207c020140200c021240204c0200c02014020000200c0201c020000200c02000020000200c02000020140200c020000202c0200c02014020440200c02000020000200c020340220c0200c0201c020140200c020000205c0200c020140201c0200c02044020340200c0204c0213c0200c02074020140200c02000020ec0200c020140202c0200c02000020000200c0205c0201c0200c02000020140200c0202c0211c0200c02014020000200c02000021ac0200c0201c020440200c02000020140200c020000201c0200c02 675831852 (by decide +kernel)

private theorem block_35652_35908 : mass 35652 35908 ≤ 586584006 :=
  certify 8 35652 0xc020140201c0200c02000020000200c0202c0204c0200c02044020140200c020d4020000200c02014020740200c02000020340200c020000201c0200c0205c020140200c020000202c0200c02014021240200c02000020000200c0201c020000200c0202c020140200c021c40201c0200c02014020ec0200c02000020f40200c02000020000200c02000020140200c0201c020340200c020140202c0200c020940201c0200c0214c020000200c020bc020140200c0202c020000200c02014020000200c0201c020000200c0207c0219c0200c02034020140200c02000020000200c020140222c0200c0205c0202c0200c0211c020340200c0201c020140200c0204c020740200c020140201c0200c02164021fc0200c020440207c0200c02000020140200c02000020d40200c020140204c0200c02034022d40200c0219402 586584006 (by decide +kernel)

private theorem block_35908_35972 : mass 35908 35972 ≤ 166937226 :=
  certify 6 35908 0x34020000200c02014020000200c0201c020a40200c02274020000200c0219c020140200c021fc0214c0200c02014020000200c0204c020940200c02000020440200c0201c020140200c020000225402 166937226 (by decide +kernel)

private theorem block_35972_35988 : mass 35972 35988 ≤ 55586439 :=
  certify 4 35972 0x1c0200c020000202c0200c02000020140200c02 55586439 (by decide +kernel)

private theorem block_35988_35992 : mass 35988 35992 ≤ 0 :=
  certify 2 35988 0xc0204402 0 (by decide +kernel)

private theorem block_35992_35993 : mass 35992 35993 ≤ 0 :=
  certify 0 35992 0x2 0 (by decide +kernel)

private theorem bound_34884_35396 : mass 34884 35396 ≤ 1280228026 :=
  append (by decide) (by decide) block_34884_35140 block_35140_35396

private theorem bound_35396_35908 : mass 35396 35908 ≤ 1262415858 :=
  append (by decide) (by decide) block_35396_35652 block_35652_35908

private theorem bound_34884_35908 : mass 34884 35908 ≤ 2542643884 :=
  append (by decide) (by decide) bound_34884_35396 bound_35396_35908

private theorem bound_35908_35988 : mass 35908 35988 ≤ 222523665 :=
  append (by decide) (by decide) block_35908_35972 block_35972_35988

private theorem bound_35988_35993 : mass 35988 35993 ≤ 0 :=
  append (by decide) (by decide) block_35988_35992 block_35992_35993

private theorem bound_35908_35993 : mass 35908 35993 ≤ 222523665 :=
  append (by decide) (by decide) bound_35908_35988 bound_35988_35993

theorem cell_34884_35993 : mass 34884 35993 ≤ 2765167549 :=
  append (by decide) (by decide) bound_34884_35908 bound_35908_35993

private theorem block_35993_36249 : mass 35993 36249 ≤ 664724861 :=
  certify 8 35993 0x84300805008030080000807008030080500813008030080000811008030080b0081d00803008000080500803008070080000803008050082900803008350080700803008110080000803008000080500803008610080b00803008050083d00803008070083b008030081d00800008030080b0080500803008000082500803008050082f008030084700800008030081700800008030080700805008030082900813008030080500807008030080000800008030084f0080d008030080000805008030080b00897008030080500800008030086d0082b00803008000080700803008000080500803008000086b00803008050081f008030080d0080b00803008070081700803008000080500803008890080700803008050080d00803008b500800008030080000800008030080000805008030080700800008030080500800 664724861 (by decide +kernel)

private theorem block_36249_36505 : mass 36249 36505 ≤ 659803160 :=
  certify 8 36249 0x8ad008030081100800008030080000807008030080b0080500803008bf0080000803008050080000803008000080000803008070081300803008000080500803008000080700803008050080b008030080d0085300803008000081100803008490080500803008070084f00803008050080d008030081700807008030083b0085900803008110080500803008970080000803008050080000803008070080b008030080000825008030082900805008030080d0086700803008050080000803008a300813008030080000800008030080700805008030082f0081100803008050080700803008000081700803008000080b008030080000805008030081f00800008030080500800008030080b00883008030080d0080700803008000080500803008130080000803008050080000803008650080d00803008070080000803 659803160 (by decide +kernel)

private theorem block_36505_36761 : mass 36505 36761 ≤ 709824194 :=
  certify 8 36505 0x8030080700805008030080b00800008030080500807008030080000811008030086d0081700803008130080500803008000084900803008050080000803008000080b008030081100807008030080000805008030080000813008030080500800008030082b00800008030080700800008030082500805008030083d0080700803008050080000803008430080d00803008000080b008030080000805008030080700800008030080500835008030080b0080700803008130081f00803008000080500803008110080000803008050081700803008070080000803008000089d008030084f0080500803008000080d00803008050080000803008000088b008030080b0080000803008070080500803008000083d00803008050080700803008000080000803008000083b008030080d00805008030081d0080b0080300805 709824194 (by decide +kernel)

private theorem block_36761_37017 : mass 36761 37017 ≤ 786329315 :=
  certify 8 36761 0x805008000080300807008170080300800008a300803008000080500803008470082f00803008050081f00803008000086700803008000080b00803008070080500803008170080d008030080500807008030080b00800008030080000811008030082b00805008030080000800008030080500800008030080000813008030080000807008030080d0080500803008000080000803008050084f00803008250080000803008070080d0080300800008050080300800008070080300805008bf008030081d0080000803008890082b00803008000080500803008070080b008030080500800008030080d00807008030081700800008030080b0080500803008830080000803008050080d00803008070081f00803008000080000803008000080500803008000080000803008050080b008030085300800008030086100800 786329315 (by decide +kernel)

private theorem block_37017_37081 : mass 37017 37081 ≤ 161982703 :=
  certify 6 37017 0x807008030080500883008030081300865008030080d00800008030080000805008030080700800008030080500811008030080000807008030081d00813008030083d0080500803008000080000803 161982703 (by decide +kernel)

private theorem block_37081_37113 : mass 37081 37113 ≤ 53919985 :=
  certify 5 37081 0x8110082b00803008050080b00803008170080000803008070081d008030080000805008030080b 53919985 (by decide +kernel)

private theorem block_37113_37129 : mass 37113 37129 ≤ 53879312 :=
  certify 4 37113 0x88900803008000080700803008000080500803 53879312 (by decide +kernel)

private theorem block_37129_37137 : mass 37129 37137 ≤ 0 :=
  certify 3 37129 0x80500847008030086b 0 (by decide +kernel)

private theorem bound_35993_36505 : mass 35993 36505 ≤ 1324528021 :=
  append (by decide) (by decide) block_35993_36249 block_36249_36505

private theorem bound_36505_37017 : mass 36505 37017 ≤ 1496153509 :=
  append (by decide) (by decide) block_36505_36761 block_36761_37017

private theorem bound_35993_37017 : mass 35993 37017 ≤ 2820681530 :=
  append (by decide) (by decide) bound_35993_36505 bound_36505_37017

private theorem bound_37017_37113 : mass 37017 37113 ≤ 215902688 :=
  append (by decide) (by decide) block_37017_37081 block_37081_37113

private theorem bound_37113_37137 : mass 37113 37137 ≤ 53879312 :=
  append (by decide) (by decide) block_37113_37129 block_37129_37137

private theorem bound_37017_37137 : mass 37017 37137 ≤ 269782000 :=
  append (by decide) (by decide) bound_37017_37113 bound_37113_37137

theorem cell_35993_37137 : mass 35993 37137 ≤ 3090463530 :=
  append (by decide) (by decide) bound_35993_37017 bound_37017_37137

private theorem block_37137_37393 : mass 37137 37393 ≤ 643952128 :=
  certify 8 37137 0x88b008030080700805008030081d0080000803008050080700803008000080b00803008000080000803008000080500803008290080d00803008050086b00803008000080000803008250080700803008a30080500803008000084300803008050080000803008000080000803008070080b008030080d00805008030085900807008030080500817008030080b0080000803008000080d00803008530080500803008070081300803008050080000803008c1008070080300800008a7008030081700805008030081f0083b008030080500800008030080700800008030080b0087f008030081d0080500803008000080000803008050080d00803008000082900803008130080000803008070080500803008000080b008030080500807008030080000849008030083500861008030080b00805008030080d0080000803 643952128 (by decide +kernel)

private theorem block_37393_37649 : mass 37393 37649 ≤ 746117605 :=
  certify 8 37393 0x803008050080000803008070083d00803008000080b00803008bf0080500803008110080000803008050081d008030080b00800008030081f00813008030080700805008030080000800008030080500807008030080000835008030080000800008030080000805008030080000817008030080500811008030080000800008030080b00807008030080000805008030080d0080000803008050089d008030081100800008030080700800008030080000805008030080000807008030080500800008030080000813008030080000825008030080b00805008030080700859008030080500800008030082f00807008030080d0081100803008000080500803008000081d00803008050080b00803008070080d008030080000817008030081100805008030080b00800008030080500871008030089500800008030083d 746117605 (by decide +kernel)

private theorem block_37649_37905 : mass 37649 37905 ≤ 555816498 :=
  certify 8 37649 0x81d0089700803008000080500803008070080000803008050082b008030080000807008030080b00800008030081300805008030080000811008030080500800008030080700800008030080d0084f008030089d0080500803008000080b00803008050086d008030083b0080d00803008000080000803008070080500803008670080000803008050080700803008170081d008030080000800008030082500805008030086b008b300803008050080b008030083d00811008030081300807008030080000805008030080b0080d008030080500861008030081d0081f008030080700843008030080000805008030082b0080700803008050082500803008000080b008030080000800008030080d00805008030080700829008030080500865008030088b0080700803008000080d008030080000805008030081700800 555816498 (by decide +kernel)

private theorem block_37905_38161 : mass 37905 38161 ≤ 499621750 :=
  certify 8 37905 0x80b00803008050080000803008000082500803008070082b008030080b0080500803008110080700803008050084300803008000082f00803008000081700803008350080500803008070081f00803008050080b008030082900807008030080000871008030080d00805008030080b0080000803008050081100803008070081300803008000080d008030080000805008030086d0080000803008050084900803008110080b008030082f008c10080300807008050080300800008bf008030080500807008030080d008000080300800008000080300800008050080300813008a300803008050080d008030082b00800008030080000807008030080000805008030080000889008030080500813008030080b0083b008030080700853008030081100805008030080d0080700803008050081f00803008a70080000803 499621750 (by decide +kernel)

private theorem block_38161_38289 : mass 38161 38289 ≤ 366258311 :=
  certify 7 38161 0x80000805008030080000865008030080500800008030080700811008030085300800008030084300805008030081d008170080300805008a7008030080000800008030080d0080000803008070080500803008250080000803008050080700803008130080d008030080b0080000803008000080500803008b500800008030080500800008030084900800008030083b00807008030080000805008030081f 366258311 (by decide +kernel)

private theorem block_38289_38305 : mass 38289 38305 ≤ 52217959 :=
  certify 4 38289 0x80000803008000080700803008950080b00803 52217959 (by decide +kernel)

private theorem block_38305_38313 : mass 38305 38313 ≤ 0 :=
  certify 3 38305 0x8070081d0080300805 0 (by decide +kernel)

private theorem block_38313_38317 : mass 38313 38317 ≤ 0 :=
  certify 2 38313 0x80500803 0 (by decide +kernel)

private theorem bound_37137_37649 : mass 37137 37649 ≤ 1390069733 :=
  append (by decide) (by decide) block_37137_37393 block_37393_37649

private theorem bound_37649_38161 : mass 37649 38161 ≤ 1055438248 :=
  append (by decide) (by decide) block_37649_37905 block_37905_38161

private theorem bound_37137_38161 : mass 37137 38161 ≤ 2445507981 :=
  append (by decide) (by decide) bound_37137_37649 bound_37649_38161

private theorem bound_38161_38305 : mass 38161 38305 ≤ 418476270 :=
  append (by decide) (by decide) block_38161_38289 block_38289_38305

private theorem bound_38305_38317 : mass 38305 38317 ≤ 0 :=
  append (by decide) (by decide) block_38305_38313 block_38313_38317

private theorem bound_38161_38317 : mass 38161 38317 ≤ 418476270 :=
  append (by decide) (by decide) bound_38161_38305 bound_38305_38317

theorem cell_37137_38317 : mass 37137 38317 ≤ 2863984251 :=
  append (by decide) (by decide) bound_37137_38161 bound_38161_38317

private theorem block_38317_38573 : mass 38317 38573 ≤ 546392023 :=
  certify 8 38317 0x8030080000800008030080700800008030080000805008030081300807008030080500800008030081100859008030080b00835008030083b0080500803008070080d008030080500813008030086100807008030088b00800008030088900805008030083d0080b00803008050081d00803008070086d008030084f00811008030080b0080500803008000080000803008050080000803008000080000803008250080d008030080700805008030080000853008030080500807008030086700829008030086b0084700803008c100805008030080b00813008030080500800008030080d0081700803008830080700803008000080500803008000081100803008050080d00803008590080b008030080700800008030081f008050080300817008070080300805008000080300800008000080300813008000080300800 546392023 (by decide +kernel)

private theorem block_38573_38829 : mass 38573 38829 ≤ 671851146 :=
  certify 8 38573 0x8290080500803008000080b00803008050082500803008c500897008030080000807008030080b0080500803008000084f008030080500800008030080d0081100803008070088900803008000080500803008530080700803008050080b008030080000800008030081100813008030080000805008030080700800008030080500800008030081f00807008030080000800008030080000805008030080d0080000803008050080000803008070080b00803008650082f00803008000080500803008000080000803008050081700803008430081d008030080000800008030080700805008030081100800008030080500807008030080000813008030080d0080b008030081700805008030080000800008030080500800008030080b0080d008030080000807008030082f008050080300829008ad008030080500811 671851146 (by decide +kernel)

private theorem block_38829_39085 : mass 38829 39085 ≤ 590590374 :=
  certify 8 38829 0x80b008030080000817008030082900859008030080700805008030080b0088b00803008050080700803008110080000803008000080000803008670080500803008170081f00803008050080000803008000080b008030080d00807008030081300805008030082b0083b008030080500800008030087f0080d00803008070081100803008000080500803008000080700803008050082f0080300800008a300803008000080b008030081100805008030080700817008030080500800008030080b0080700803008000080000803008000080500803008a70080d008030080500800008030080700861008030081300800008030082500805008030083b00811008030080500800008030082f00800008030080b0080000803008070080500803008000083500803008050080700803008000084700803008000080d00803 590590374 (by decide +kernel)

private theorem block_39085_39341 : mass 39085 39341 ≤ 688813602 :=
  certify 8 39085 0x8030088b0080500803008250084300803008050080000803008070080000803008000081300803008170080500803008000080d00803008050080000803008650081100803008a30080b00803008070080500803008ad0086b008030080500807008030080b00825008030081100800008030080d00805008030080000800008030080500800008030080000800008030083d008070080300800008050080300871008000080300805008c500803008000081300803008070080000803008950080500803008000080700803008050082b008030080d0083500803008000080000803008000080500803008070080b00803008050080d00803008000080700803008000086d008030080b0080500803008130080000803008050080000803008070080000803008000083d008030080000805008030080d008000080300805 688813602 (by decide +kernel)

private theorem block_39341_39469 : mass 39341 39469 ≤ 355358653 :=
  certify 7 39341 0x83d008030081300800008030080b00805008030080000867008030080500800008030080000871008030082f00807008030085900805008030084f0080000803008050080b00803008000089d00803008070081f008030080000805008030080b0080700803008050080000803008350080d008030080000800008030080000805008030080700800008030080500817008030081300807008030080000800 355358653 (by decide +kernel)

private theorem block_39469_39533 : mass 39469 39533 ≤ 126554732 :=
  certify 6 39469 0x803008070081d008030080b00800008030082b0080500803008000080000803008050080000803008000087f008030084900811008030080700805008030080d0080b008030080500807008030081d 126554732 (by decide +kernel)

private theorem block_39533_39534 : mass 39533 39534 ≤ 0 :=
  certify 0 39533 0xd 0 (by decide +kernel)

private theorem bound_38573_39085 : mass 38573 39085 ≤ 1262441520 :=
  append (by decide) (by decide) block_38573_38829 block_38829_39085

private theorem bound_38317_39085 : mass 38317 39085 ≤ 1808833543 :=
  append (by decide) (by decide) block_38317_38573 bound_38573_39085

private theorem bound_39085_39469 : mass 39085 39469 ≤ 1044172255 :=
  append (by decide) (by decide) block_39085_39341 block_39341_39469

private theorem bound_39469_39534 : mass 39469 39534 ≤ 126554732 :=
  append (by decide) (by decide) block_39469_39533 block_39533_39534

private theorem bound_39085_39534 : mass 39085 39534 ≤ 1170726987 :=
  append (by decide) (by decide) bound_39085_39469 bound_39469_39534

theorem cell_38317_39534 : mass 38317 39534 ≤ 2979560530 :=
  append (by decide) (by decide) bound_38317_39085 bound_39085_39534

end ChenSections.WindowSieve
