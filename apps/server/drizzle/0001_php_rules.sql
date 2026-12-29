ALTER TABLE "jail_sentences" RENAME COLUMN "return_to" TO "arrested_at";--> statement-breakpoint
ALTER TABLE "players" DROP CONSTRAINT "players_energy_check";--> statement-breakpoint
ALTER TABLE "tribe_armies" DROP CONSTRAINT "tribe_armies_mercenaries_check";--> statement-breakpoint
ALTER TABLE "players" ALTER COLUMN "mana" SET DEFAULT 3;--> statement-breakpoint
ALTER TABLE "players" ALTER COLUMN "attack" SET DEFAULT 0.001;--> statement-breakpoint
ALTER TABLE "players" ALTER COLUMN "shooting" SET DEFAULT 0.001;--> statement-breakpoint
ALTER TABLE "players" ALTER COLUMN "magic" SET DEFAULT 0.001;--> statement-breakpoint
ALTER TABLE "players" ALTER COLUMN "dodge" SET DEFAULT 0.001;--> statement-breakpoint
ALTER TABLE "players" ALTER COLUMN "smelting" SET DEFAULT 0.001;--> statement-breakpoint
ALTER TABLE "players" ALTER COLUMN "robbery" SET DEFAULT 0.001;--> statement-breakpoint
ALTER TABLE "players" ALTER COLUMN "espionage" SET DEFAULT 0.001;--> statement-breakpoint
ALTER TABLE "players" ADD COLUMN "pack_size" integer DEFAULT 1 NOT NULL;--> statement-breakpoint
ALTER TABLE "tribe_astral" ADD COLUMN "machine_ready" boolean DEFAULT false NOT NULL;--> statement-breakpoint
ALTER TABLE "unfinished_works" DROP COLUMN "ring";--> statement-breakpoint
ALTER TABLE "tribe_armies" ADD CONSTRAINT "tribe_armies_mercenaries_check" CHECK ("tribe_armies"."mercenaries" >= 0);